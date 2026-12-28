module
public import Bridge.K1Field
import OAI.NumberTheory.Transcendence.PeriodBounds.SweepEstimates.ColumnEnergiesProofs
import OAI.NumberTheory.Transcendence.PeriodBounds.SweepEstimates.ClampedSpeedsProofs
import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.ComplexProofs
import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.TailProofs
import OAI.NumberTheory.Transcendence.PeriodBounds.ThetaGates.PuncturedDomainsProofs
import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MetricMesh.ReferenceChartsProofs
public import Bridge.K1Edge
public import Bridge.K1Rank
public import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.ShortCalibration
import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.ShearCalibration.CostDecayProofs
import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.Jet.FrameBoundsProofs
import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.Jet.FrameBoundsResults
import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.Jet.FrameProofs
import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.Jet.EdgeBoundsProofs
import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.Jet.LoopProofs
import OAI.NumberTheory.Transcendence.PeriodBounds.CentroidCosts.GateStability
import OAI.NumberTheory.Transcendence.PeriodBounds.Crossing.CyclicCrossingProofs
import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.AnnularComparison.ConeRobustnessProof
import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.AnnularComparison.IdealProofs
import OAI.NumberTheory.Transcendence.PeriodBounds.RegistryProofs
import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.KernelCoversProofs
import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.CardProofs
import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.EnergyBoundsResults
import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.DiskLiftProofs
import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.QuotientMetricResults
import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.EnergyBoundsProofs

/-! Full norm estimates reduced to the scalar two-disc estimate. -/
public section
namespace AbsoluteHodge.Bridge.K1
open OAI.NumberTheory.Transcendence PeriodBounds HodgeBounds ShearCalibration
open AnnularComparison SurfaceMetric SurfaceEnergy.JetCost

attribute [local instance] Arena.Facts.holds GlobalRecentering.holds OperatorBounds.holds
  Primed.of_prerequisites Guarded.of_prerequisites Ideals.holds Hoist.holds Keel.holds Hull.holds Portage.holds
  ArenaPricing.holds Expo.FinitePricing.holds H6Bound.holds

attribute [local instance] FullBandLaws.holds Vec.Speed.holds Vec.MoreSpeed.holds
  Vec.Meter.holds Vec.Variations.holds StateSpace.ContragredientLaw.holds
  StateSpace.IntegerLaw.holds Plank.holds CyclicCoordinates.Claims.holds

theorem thermal_recovery : ThermalRecoveryLaw := by
  have depth : CoverDepthLaw := coverDepthLaw_holds
  have tabs : TabIsometry.{1,1} := TabIsometry.holds
  have price : BalanceClaim :=
    balance_holds Amplification.holds DoubleLeakage.holds edge_transfer initial_bound
  intro digit spaces
  exact rankBound_holds (shortCalibration_holds
    Jet.Anchorage.holds Jet.Harbors.holds Jet.SquareFrame.holds Jet.EdgeShort.holds
    Jet.LoopError.holds NegativeDrift.holds price)

theorem budgets : ExistenceOfBudgets :=
  existenceOfBudgets_holds grid_inputs field_estimate

theorem norm_of_scalar [ScalarTest.{1}] : HodgeNormEstimate := by
  have depth : CoverDepthLaw := coverDepthLaw_holds
  intro _ _ _ α Z
  exact hodgeNormEstimate_holds (profileCalibration_holds grid_inputs) budgets thermal_recovery Z

end AbsoluteHodge.Bridge.K1

