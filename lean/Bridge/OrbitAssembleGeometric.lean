module
public import Bridge.OrbitAssemblePanel
public import Bridge.OrbitConflict
public import Bridge.ScreenPPActive
public import Bridge.ScreenGeometric

/-! Apply the packet contradiction to the positive active comparison
and, independently, the effective geometric comparison. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.OrbitFrame
open Matrix Filter Isolate
open OAI.NumberTheory.Transcendence MumfordTate.Spec
open PeriodBounds PeriodBounds.MarkedSystems PeriodBounds.GeometricFamilies
open PeriodBounds.SchwarzBounds PeriodBounds.ArithmeticOrbits PeriodBounds.ReturnBounds
attribute [local instance] binary

variable [Arena.Facts] {W : Hall} {σ ι I : Type} [Fintype σ] [Fintype ι] [Fintype I]
    [DecidableEq I] {g : ι → W.A} {idx : σ → ι} {c : ℕ → Couple W g idx}
    {k : Stage} {γ α : ℝ} {v : I → ℤ}
    {M Y : Panel 2 W (Option I)} {A : Pairing (Option I)}
    {u : Ultrafilter ℕ} {η : ℝ → ℝ}

theorem positive_floor {n : Type} [Fintype n] [DecidableEq n] {X : Screen W n}
    {N : ℕ} (hu : (u : Filter ℕ) ≤ atTop)
    (hc : FullAt u False PP.floor (fun _ : Unit => X) N) : PositiveAt X N :=
  ⟨u,hu,PP.floor,fun y _ => PP.floor_pos y,hc⟩

theorem fixed_geometric (labels : ResidueLabelExistence) (ho : FullOrbitBound)
    (effective : Y.toArithmeticSystem.Integral) (wt : Option I → ℤ) (hy : Y.Geo)
    {w : Ultrafilter ℕ} (hw : (w : Filter ℕ) ≤ atTop)
    (coarse : ∀ᶠ N in atTop, FullAt w False η (fun _ : Unit => PanelScreen.screen effective wt) N)
    (int : M.toArithmeticSystem.Integral) (ht : UnitTwist effective.onAnchorZ int.onAnchorZ)
    (hm : M.Sound) (hg : A.Pure (M.fiber W.zero).F)
    (h1 : ∀ x ∈ (M.fiber W.zero).F 1, (fun a => (mark v a : ℂ)) ⬝ᵥ x = 0)
    (hu : (u : Filter ℕ) ≤ atTop)
    (fine : ∃ᶠ N in atTop, FullAt u False PP.floor (fun _ : Unit => markedScreen int (mark v)) N)
    (unit : ∀ a, (M.onAnchor a).val *ᵥ Pi.single none 1 = Pi.single none 1)
    (trail : Trail c k γ α) :
    ∀ᶠ j in atTop, ∀ a ∈ Gamma M.toArithmeticSystem (c j).pass,
      coords ℚ_[2] v ᵥ* a.val = coords ℚ_[2] v :=
  fixed_gamma impossible labels ho (PanelScreen.geo_full effective wt hy w hw η coarse)
    int ht hm hg h1 (fine.mono fun _ hn => positive_floor hu hn) unit trail

end AbsoluteHodge.Bridge.OrbitFrame
