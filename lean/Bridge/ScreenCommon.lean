module
public import Bridge.SeedTrails
public import Bridge.SeedSlip
public import Bridge.ScreenPanel

/-! Choosing the trail after a pointed passage lets all panels on the new base
use the same sequence. This does not lift any prescribed sequence of pairs. -/
@[expose] public noncomputable section

namespace AbsoluteHodge.Bridge.PanelScreen

open OAI.NumberTheory.Transcendence.PeriodBounds MarkedSystems ArithmeticOrbits SchwarzBounds ReturnBounds
open Filter _root_.Topology

attribute [local instance] binary

variable {W H : Hall} {σ ι n : Type} [Fintype σ] [Fintype ι] [Fintype n] [DecidableEq n]
  {g : ι → H.A} {idx : σ → ι} {c : ℕ → Couple H g idx} {k : Stage} {γ α : ℝ}

/-- Choose the common base first, then choose a single trail for every system on it. -/
theorem after_pass (w : Pass H W) (hw : w.Pointed) (a : W.A) (ha : Transcendental ℚ (W.a a)) :
    ∃ (ι : Type) (_ : Fintype ι) (g : ι → H.A) (m : ℕ) (idx : Fin (m+1) → ι),
      g (idx 0) = w.ψ a ∧ Transcendental ℚ (H.a (g (idx 0))) ∧
      ∃ (c : ℕ → Couple H g idx) (k : Stage) (γ α : ℝ), Trail c k γ α := by
  classical
  obtain ⟨s,hs⟩ := Algebra.FiniteType.out (R := H.E) (A := H.A)
  let g : Option s → H.A
    | none => w.ψ a
    | some x => x.val
  have gen : Generates H g := by
    refine top_unique ?_
    rw [← hs]
    exact Algebra.adjoin_mono fun x hx => ⟨some ⟨x,hx⟩, rfl⟩
  have ht : Transcendental ℚ (H.a (g none)) := by
    change Transcendental ℚ (w.pt H.a a)
    rw [hw.anchored]
    exact ha
  obtain ⟨m,j,hj,r⟩ := trails gen none ht
  exact ⟨_,inferInstance,g,m,j,by rw [hj],by rw [hj]; exact ht,r⟩

theorem gamma_pass (w : Pass H W) (X : ArithmeticSystem 2 W n) {Z : Hall} (f : Pass Z H) :
    Gamma X (w.comp f) = Gamma (X.pull w) f := by
  rw [Gamma, X.pull_comp, Gamma]

variable [Arena.Facts]

theorem gamma_full (trail : Trail c k γ α) (orb : FullOrbitBound) {X : ArithmeticSystem 2 H n}
    (int : X.Integral) (Y : Screen H n) (hy : FullComparisonData Y) (e : Y.ρ = int.onAnchorZ) :
    LinkedOrbitBounds k.k (fun i => Gamma X (c i).pass) := by
  have h := orb Y hy _ _ (slow_coarse trail)
  change LinkedOrbitBounds k.k (fun i => arithmetic Y.ρ (c i).pass) at h
  simp_rw [e,arithmetic_onAnchorZ] at h
  exact h

theorem gamma_two (trail : Trail c k γ α) (orb : TwoSidedOrbitBound) {X : ArithmeticSystem 2 H n}
    (int : X.Integral) (Y : Screen H n) (hy : TwoSidedComparisonData Y) (e : Y.ρ = int.onAnchorZ) :
    LinkedOrbitBounds k.k (fun i => Gamma X (c i).pass) := by
  have h := orb Y hy _ _ (slow_coarse trail)
  change LinkedOrbitBounds k.k (fun i => arithmetic Y.ρ (c i).pass) at h
  simp_rw [e,arithmetic_onAnchorZ] at h
  exact h

theorem gamma_widened (w : Widen H W) (X : ArithmeticSystem 2 W n) (int : X.Integral)
    (trail : Trail c k γ α) (orb : TwoSidedOrbitBound)
    (Y : Screen H n) (hy : TwoSidedComparisonData Y) (e : Y.ρ = (int.pull w.toPass).onAnchorZ) :
    LinkedOrbitBounds k.k (fun i => Gamma X (w.toPass.comp (c i).pass)) := by
  simp_rw [gamma_pass]
  exact gamma_two trail orb (int.pull w.toPass) Y hy e

theorem gamma_of_comparison (trail : Trail c k γ α) (orb : TwoSidedOrbitBound)
    {Y : Panel 2 H n} (int : Y.toArithmeticSystem.Integral) (wt : n → ℤ)
    (h : Y.Sound) (eff : (Y.fiber H.zero).F 0 = ⊤)
    (cmp : ∃ᶠ N in atTop, ∃ a lo hi, Window a lo hi ∧
      ∃ η, DoubleComparisonAt η (fun _ : Unit => screen int wt) N Bool a lo hi) :
    LinkedOrbitBounds k.k (fun i => Gamma Y.toArithmeticSystem (c i).pass) :=
  gamma_two trail orb int (screen int wt) (screen_two int wt h eff cmp) rfl

end AbsoluteHodge.Bridge.PanelScreen
