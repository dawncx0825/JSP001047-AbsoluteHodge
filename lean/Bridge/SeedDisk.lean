module
public import Bridge.SeedRetention

/-! A common disk and complexity threshold for all branches of the equations. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.SeedRetention
open Filter MvPolynomial Real OAI.NumberTheory.Transcendence.PeriodBounds.ReturnBounds
variable {σ ι : Type} [Fintype ι] [Fintype σ] {x : ι → ℂ} {s : Stage}
    {idx : σ → ι} {e : ℕ → Equations idx} {κ : ℝ}

omit [Fintype ι] [Fintype σ] in
theorem enlarge {r t : ℝ} (h : r ≤ t) {E : Equations idx} (hu : E.Bounded r) :
    E.Bounded t := fun i => Heights.sizeBound_iff.mpr ((Heights.sizeBound_iff.mp (hu i)).trans h)

theorem cheap (cost : Costs) (h : Seed s x κ e) :
    ∃ q, s.Little q ∧ ∀ n, (e n).Costs (q n) := by
  obtain ⟨d,hd⟩ := cost σ ι idx
  obtain ⟨q,hq,hh⟩ := h.size
  refine ⟨_,(hq.max (s.little_const 2)).pow d,fun n =>
    hd _ (le_max_right _ _) _ (enlarge (le_max_left _ _) (hh n))⟩

theorem gaps (g : GapsAt ℂ) (h : Seed s x κ e) {β : ℝ} (hb : β ∈ Set.Ioo (1 - κ) 1) :
    ∃ δ > (0:ℝ), ∀ᶠ n in atTop, let K := s.k n
      (e n).Bounded (K ^ δ) ∧
      RootGap (x ∘ idx) K (K ^ δ) (exp (-(K ^ β))) ∧
      ValueGap idx (x ∘ idx) K (K ^ δ) (exp (-(K ^ β))) := by
  obtain ⟨δ,hδ,hu⟩ := g σ (x ∘ idx) κ h.mem β hb ι idx
  obtain ⟨q,hq,hh⟩ := h.size
  refine ⟨δ,hδ,?_⟩
  filter_upwards [hq δ hδ,s.grows.eventually hu] with n hn ht
  exact ⟨enlarge ((le_abs_self _).trans hn) (hh n),ht (h.sep n)⟩

def nearby (x : ι → ℂ) (s : Stage) (e : ℕ → Equations idx)
    (err : ℕ → ℝ) (n : ℕ) : Set (ι → ℂ) :=
  {y | ‖y - x‖ ≤ err n ∧ ∃ A ∈ omega (x ∘ idx) (s.k n), (e n).Solves A y}

theorem retain (g : GapsAt ℂ) (h : Seed s x κ e) {err : ℕ → ℝ} (he : s.Faint err)
    (P : MvPolynomial ι ℂ) (hl : ∀ᶠ q : ℝ in atTop, LowPoly q P)
    (hp : eval x P = 0) :
    ∀ᶠ n in atTop, ∀ y ∈ nearby x s e err n, eval y P = 0 := by
  obtain ⟨β,hβ⟩ := exists_between (sub_lt_self 1 h.mem.1)
  obtain ⟨δ,hδ,hs⟩ := gaps g h hβ
  obtain ⟨c,hc⟩ := eventually_atTop.1 hl
  filter_upwards [hs,s.little_const c δ hδ,small P hp he hβ.2] with n hn hn' hv
  rintro y ⟨hy,A,hA,hv'⟩
  by_contra hz
  exact (hv y hy).not_ge (hn.2.2 (e n) hn.1 A hA y hv' P
    (hc _ ((le_abs_self _).trans hn')) hz)

end AbsoluteHodge.Bridge.SeedRetention
