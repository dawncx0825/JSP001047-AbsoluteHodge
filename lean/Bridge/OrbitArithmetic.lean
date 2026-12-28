module
public import Bridge.OrbitAssembleGeometric
import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.PuiseuxBounds.FrameOrderProof
import OAI.NumberTheory.Transcendence.PeriodBounds.Arena.CalculusProofs
import OAI.NumberTheory.Transcendence.PeriodBounds.FlagInterpolation.OrientationComparisonProofs
import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MetricMesh.ReferenceChartsProofs
import OAI.NumberTheory.Transcendence.PeriodBounds.ArithmeticOrbits.Packets.Construction
import OAI.NumberTheory.Transcendence.PeriodBounds.ArithmeticOrbits.Dyadic.Comparison
import OAI.NumberTheory.Transcendence.PeriodBounds.ArithmeticOrbits.Dyadic.Separation
import OAI.NumberTheory.Transcendence.PeriodBounds.ArithmeticOrbits.TransportProof

/-! Supply all packet, residue label and dyadic orbit bound prerequisites. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.OrbitFrame
open Matrix Filter Isolate
open OAI.NumberTheory.Transcendence MumfordTate.Spec
open PeriodBounds PeriodBounds.MarkedSystems PeriodBounds.GeometricFamilies
open PeriodBounds.SchwarzBounds PeriodBounds.ArithmeticOrbits PeriodBounds.ReturnBounds
attribute [local instance] binary

theorem arena_laws : Arena.Facts := Arena.Facts.holds
attribute [local instance] arena_laws

theorem residue_labels : ResidueLabelExistence :=
  ResidueLabelExistence.of_prerequisites HodgeBounds.PuiseuxBounds.DipFacts.of_prerequisites

theorem orbit_bound : FullOrbitBound := by
  let := CyclicCoordinates.Claims.holds
  let := FullBand.Nesting.holds
  let d := Dispatch.of_prerequisites
  intro _ _ _ _ _ T
  exact FullOrbitBound.of_prerequisites d (PacketSupply.of_prerequisites d)
    (Roped.of_prerequisites d) InsertionMatch.ThinDyadicGapBound.of_prerequisites T

variable {W : Hall} {σ ι I : Type} [Fintype σ] [Fintype ι] [Fintype I]
    [DecidableEq I] {g : ι → W.A} {idx : σ → ι} {c : ℕ → Couple W g idx}
    {k : Stage} {γ α : ℝ} {v : I → ℤ}
    {M Y : Panel 2 W (Option I)} {A : Pairing (Option I)}
    {u : Ultrafilter ℕ} {η : ℝ → ℝ}

theorem fixed_arithmetic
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
  fixed_geometric residue_labels orbit_bound effective wt hy hw coarse int ht hm hg h1 hu fine unit trail

end AbsoluteHodge.Bridge.OrbitFrame

