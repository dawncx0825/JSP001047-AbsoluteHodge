module
public import Bridge.SeedDisk
import OAI.NumberTheory.Transcendence.Arith.AlgHeight.Basic
public import OAI.NumberTheory.Transcendence.PeriodBounds.ReturnBounds.Approximation
import OAI.NumberTheory.Transcendence.PeriodBounds.ReturnBounds.Heights.ScaleDichotomyProofs

/-! One subpower allowance pays both for the equations and the degree
of the field of definition of the chosen geometric component. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.SeedRetention
open Filter OAI.NumberTheory.Transcendence.PeriodBounds.ReturnBounds
variable {ι σ : Type} [Fintype ι] [Fintype σ] {idx : σ → ι}

omit [Fintype ι] in
theorem independent {s : Stage} {x : ι → ℂ} {κ : ℝ} {e : ℕ → Equations idx}
    (h : Seed s x κ e) : AlgebraicIndependent ℚ (x ∘ idx) := by
  have ha := (Heights.Dichotomy.holds.arch s (x ∘ idx)).ai
    ⟨κ,h.mem.1,Eventually.of_forall h.sep⟩
  exact ha.restrictScalars (algebraMap ℚ (algebraicClosure ℚ ℂ)).injective

omit [Fintype σ] in
theorem enlarge_cost {q t : ℝ} (h : q ≤ t) {e : Equations idx}
    (he : e.Costs q) : e.Costs t := by
  refine ⟨enlarge h he.bounded,Heights.sizeBound_iff.mpr
    ((Heights.sizeBound_iff.mp he.bound_D).trans h),he.degree.trans h,?_⟩
  intro L _ _ A b hs
  exact (he.height hs).trans (mul_le_mul_of_nonneg_right h
    (add_nonneg zero_le_one (OAI.NumberTheory.Transcendence.Arith.affineHeight_nonneg A)))

omit [Fintype σ] in
theorem branch_cost {s : Stage} {e : ℕ → Equations idx}
    (h : ∃ q, s.Little q ∧ ∀ n, (e n).Costs (q n)) (D : ℕ) :
    ∃ q, s.Little q ∧ ∀ n, (e n).Costs (q n) ∧
      ((D * (e n).degree : ℕ) : ℝ) ≤ q n := by
  obtain ⟨q,hq,hh⟩ := h
  refine ⟨_,hq.max ((s.little_const (D:ℝ)).mul hq),fun n =>
    ⟨enlarge_cost (le_max_left _ _) (hh n),?_⟩⟩
  rw [Nat.cast_mul]
  exact (mul_le_mul_of_nonneg_left (hh n).degree (Nat.cast_nonneg D)).trans (le_max_right _ _)

end AbsoluteHodge.Bridge.SeedRetention
