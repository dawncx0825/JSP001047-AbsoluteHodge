module
public import OAI.NumberTheory.Transcendence.PeriodBounds.ReturnBounds.Heights.ScaleDichotomy
import all OAI.NumberTheory.Transcendence.PeriodBounds.ReturnBounds.Heights.Scale
import OAI.NumberTheory.Transcendence.PeriodBounds.ReturnBounds.ScaleArithmetic

/-! A single sequence of nonzero equations attaining every subpower bound. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.SeedHaze
open Filter MvPolynomial Real
open OAI.NumberTheory.Transcendence.PeriodBounds.ReturnBounds Heights
variable {σ : Type} {s : Stage} {a : σ → ℂ}

theorem of_small (h : ∀ t : ℝ, 0 < t → ∀ᶠ n in atTop,
    ∃ P : MvPolynomial σ ℤ, P ≠ 0 ∧
      (P.totalDegree : ℝ) ≤ s.k n ^ t ∧ log (coeffMax P) ≤ s.k n ^ t ∧
      ‖aeval a P‖ ≤ exp (-(s.k n))) : ∃ P, Haze s a P := by
  classical
  let ok (n : ℕ) (t : ℝ) (P : MvPolynomial σ ℤ) :=
    (P.totalDegree : ℝ) ≤ s.k n ^ t ∧ log (coeffMax P) ≤ s.k n ^ t ∧
      ‖aeval a P‖ ≤ exp (-(s.k n))
  obtain ⟨d,hn,hd,hq⟩ := diagonal_pos
    (fun t n => ∃ P : MvPolynomial σ ℤ, P ≠ 0 ∧ ok n t P) h
  have hx (n : ℕ) : ∃ P : MvPolynomial σ ℤ, P ≠ 0 ∧
      ((∃ Q, Q ≠ 0 ∧ ok n (d n) Q) → ok n (d n) P) := by
    by_cases e : ∃ Q, Q ≠ 0 ∧ ok n (d n) Q
    · obtain ⟨P,hp,hu⟩ := e
      exact ⟨P,hp,fun _ => hu⟩
    · exact ⟨1,one_ne_zero,fun h0 => (e h0).elim⟩
  choose P hp hu using hx
  have hb : ∀ᶠ n in atTop, ok n (d n) (P n) := hq.mono hu
  refine ⟨P,hp,(little_weight_iff P).mpr ⟨?_,?_⟩,?_⟩
  · refine little_iff.mpr ⟨d,hn,hd,?_⟩
    filter_upwards [hb] with n he
    exact (Real.norm_of_nonneg (Nat.cast_nonneg _)).trans_le he.1
  · refine little_iff.mpr ⟨d,hn,hd,?_⟩
    filter_upwards [hb] with n he
    exact (Real.norm_of_nonneg (coeff_log_nonneg _)).trans_le he.2.1
  · intro t ht
    filter_upwards [hb] with n he
    exact he.2.2.trans (exp_le_exp.mpr (neg_le_neg
      ((rpow_le_rpow_of_exponent_le (s.one_lt n).le ht.2.le).trans_eq (rpow_one _))))

end AbsoluteHodge.Bridge.SeedHaze
