module
public import Bridge.OrbitRealDual
public import Bridge.OrbitAssembleGeometric

/-! From the active comparison for the dual of a shifted system,
to eventual geometric invariance of the prescribed rational class. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.Disk
open OAI.NumberTheory.BirchSwinnertonDyer BSD Plate Sing Filter
open OAI.NumberTheory.Transcendence MumfordTate.Spec
open PeriodBounds PeriodBounds.MarkedSystems PeriodBounds.ReturnBounds
open PeriodBounds.ArithmeticOrbits PeriodBounds.SchwarzBounds Matrix OrbitFrame Isolate
open scoped BSD.Common.Analytic
attribute [local instance] binary

variable {W : Hall} {Y : QP W.A} (hY : Y.Proj) {p : ℕ}
    {I ι : Type} [Fintype I] [DecidableEq I] [Fintype ι] {g : ι → W.A}
    {X : ArithmeticSystem 2 W I} {b : I → qFiber Y (2*(p:ℤ)) W.zero}
    {v : qFiber Y (2*(p:ℤ)) W.zero}
    {M : Panel 2 W (Option I)} {A : Pairing (Option I)}
    {Z : Screen W (Option I)}

theorem trailFixedQ_of_gamma (hb : BettiColumns hY X b)
    {u : I → ℚ} (hv : ∑ j, u j • b j = v)
    (hf : ∀ (w : I → ℤ) (d : ℚ), Clears u w d →
      ∀ (m : ℕ) (idx : Fin (m+1) → ι) (c : ℕ → Couple W g idx)
        (k : Stage) (γ α : ℝ), Trail c k γ α →
      ∀ᶠ j in atTop, ∀ a ∈ Gamma (rowSystem X p) (c j).pass,
        coords ℚ_[2] w ᵥ* a.val = coords ℚ_[2] w) : trailFixedQ hY v g := by
  obtain ⟨w,d,hd⟩ := clear_row u
  intro m idx c k γ α tr
  exact (hf w d hd m idx c k γ α tr).mono fun _ h =>
    fixedQ_of_gamma hY hb (rowSystem_dual X p) hv hd h

variable [Arena.Facts]

theorem trailFixedQ_of_one_row (hb : BettiColumns hY X b)
    {u : I → ℚ} (hv : ∑ j, u j • b j = v)
    {w : I → ℤ} {d : ℚ} (hd : Clears u w d)
    (labels : ResidueLabelExistence) (ho : FullOrbitBound) (hz : FullComparisonData Z)
    (int : M.toArithmeticSystem.Integral) (ht : UnitTwist Z.ρ int.onAnchorZ)
    (hm : M.Sound) (hg : A.Pure (M.fiber W.zero).F)
    (h1 : ∀ x ∈ (M.fiber W.zero).F 1, (fun a => (mark w a : ℂ)) ⬝ᵥ x = 0)
    (hc : ∃ᶠ N in atTop, PositiveAt (markedScreen int (mark w)) N)
    (he : M.toArithmeticSystem = rowSystem X p) : trailFixedQ hY v g := by
  have hu (a : W.Anchor) : (M.onAnchor a).val *ᵥ Pi.single none 1 = Pi.single none 1 := by
    rw [he]
    exact rowSystem_unit X p a
  intro m idx c k γ α tr
  have h := fixed_gamma impossible labels ho hz int ht hm hg h1 hc hu tr
  rw [he] at h
  exact h.mono fun _ h' => fixedQ_of_gamma hY hb (rowSystem_dual X p) hv hd h'

end AbsoluteHodge.Bridge.Disk
