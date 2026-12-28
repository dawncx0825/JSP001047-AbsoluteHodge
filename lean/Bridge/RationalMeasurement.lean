module
public import Bridge.OrbitRealService
public import Bridge.PointedConstants
public import Bridge.PrincipalPropagation
public import Bridge.MotionTarget
public import OAI.NumberTheory.Transcendence.PeriodBounds.GeometricFamilies.Polarization.Global
import OAI.NumberTheory.Transcendence.PeriodBounds.GeometricFamilies.VariationProofs
import OAI.NumberTheory.Transcendence.PeriodBounds.GeometricFamilies.CohomologyProofs
import OAI.NumberTheory.Transcendence.PeriodBounds.GeometricFamilies.FunctorialityProofs
import OAI.NumberTheory.Transcendence.PeriodBounds.GeometricFamilies.GeneratorsProofs
import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.CompatibleMapsResults
import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.CompatibleClosure
import OAI.NumberTheory.Transcendence.IteratedPeriods.GeometricWeights
public import ComparisonBridge.Full

/-! A measurement, including the marked ambient quotient, on a pointed
refinement of any base. All geometric comparison laws are instantiated. -/
public section
namespace AbsoluteHodge.Bridge.Disk
open AlgebraicGeometry CategoryTheory
open OAI.NumberTheory.Transcendence MumfordTate.M Betti Cell Curves
open PeriodBounds PeriodBounds.MarkedSystems PeriodBounds.GeometricFamilies

theorem projective_glow : ProjectivePolarizations := by
  let := CohomologyFiberLaws.holds
  let := BettiMarkingLaws.holds
  let := MarkedGeneratorLaws.holds
  let := GeometricPeriods.Tin.holds
  let := GriffithsVariation.holds
  let := cove
  let := HorizontalClosure.holds
  let := MarkedSystems.HodgeEstimate.of_prerequisites
  let := IteratedPeriods.GeometricWeightTheory.holds
  let := IteratedPeriods.GeometricSystemFacts.holds
  let := MumfordTate.FrameMixed.assembled
  let := Cell.Frames.PeriodBC.assembled
  let := Geo.Mixed.assembled
  exact ProjectivePolarizations.of_prerequisites

namespace Layers.Front
variable [Digit]
attribute [local instance] Analytic.Connectivity.assembled AnalyticMoves.assembled

theorem pointed_measurement
    (A : SchFT ℚ) [Smooth A.π] [IsAffine A.X] [PathConnectedSpace (A.pt ratCx)]
    {d : ℕ} (hd : 0 < d) (dim : ∀ x, A.π.rdim x = 2*d) :
    ∃ (F : Front d) (_ : F.A ≅ A)
      (O : Tests (F := F.pad) (X := F.X) F.product a₁ a₂ d)
      (L : IntermediateField ℚ ℂ), FiniteDimensional ℚ L ∧
        ∀ (H : Hall) {ι : Type} [Finite ι] (x : ι → ℂ),
          ∃ (D : Hall) (g : Pass D H), g.Pointed ∧ Function.Injective D.a ∧ L ≤ D.E ∧
            (∀ i, x i ∈ Set.range D.a) ∧ ∃ (P : O.D.Platform D) (Y : Output O P) (s : LineSource D),
              s = Y.source ∧ s.C = P.C := by
  let := Resolution.assembled
  let := AnRegular.assembled
  let := Poincare.assembled
  let := BettiMarkingLaws.holds
  let := MarkedGeneratorLaws.holds
  let := projective_glow
  let := GriffithsVariation.holds
  obtain ⟨F,e,O,L,hL,go⟩ := realize WeakLefschetz.Boundary.assembled A hd dim
  refine ⟨F,e,O,L,hL,?_⟩
  intro H ι _ x
  obtain ⟨D,g,hg,hi,le,hx⟩ := with_constants H L x
  exact ⟨D,g,hg,hi,le,hx,go D le⟩

end Layers.Front
end AbsoluteHodge.Bridge.Disk
