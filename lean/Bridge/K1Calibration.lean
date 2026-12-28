module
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

/-! From edge costs and tail decay to calibrated rank-two transport. -/
public section
namespace AbsoluteHodge.Bridge.K1
open OAI.NumberTheory.Transcendence PeriodBounds HodgeBounds ShearCalibration
open AnnularComparison SurfaceMetric SurfaceEnergy.JetCost

attribute [local instance] Arena.Facts.holds GlobalRecentering.holds OperatorBounds.holds
  Primed.of_prerequisites Guarded.of_prerequisites Ideals.holds Hoist.holds Keel.holds Hull.holds Portage.holds
  ArenaPricing.holds Expo.FinitePricing.holds H6Bound.holds

theorem rank_estimate : RankTwoEstimate := by
  have depth : CoverDepthLaw := coverDepthLaw_holds
  have tabs : TabIsometry.{1,1} := TabIsometry.holds
  have price : BalanceClaim :=
    balance_holds Amplification.holds DoubleLeakage.holds edge_transfer initial_bound
  intro digit spaces
  exact rankEstimate_holds (rankBound_holds (shortCalibration_holds
    Jet.Anchorage.holds Jet.Harbors.holds Jet.SquareFrame.holds Jet.EdgeShort.holds
    Jet.LoopError.holds NegativeDrift.holds price))

end AbsoluteHodge.Bridge.K1
