module
public import Bridge.K1Calibration
import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.ComplexResults
import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.LevelFourCurveProof
import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.LevelThreeCurveProofs
import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.QuotientMetricResults
import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.DiskLiftProofs
import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.EnergyBoundsProofs
import OAI.NumberTheory.Transcendence.PeriodBounds.SweepEstimates.ClampedSpeedsProofs
import OAI.NumberTheory.Transcendence.Proofs.CurvePeriodFoundations
import OAI.NumberTheory.Transcendence.Proofs.PeriodComparisonEstimates
import OAI.NumberTheory.Transcendence.Schanuel.EllipticReturn.HalfPeriod

/-! Actual packet surveys obey rank-two transport. -/
public section
namespace AbsoluteHodge.Bridge.K1
open OAI.NumberTheory.Transcendence PeriodBounds Vec SurfaceMetric HodgeBounds
open ShearCalibration LimitStates Filter Schanuel.MovingFlags

attribute [local instance] OriginalSpaceLaws.holds FullBand.Core.holds Arena.Facts.holds
  StateSpace.CoreLaw.holds StateSpace.TensorFacts.holds ArenaPricing.holds Expo.FinitePricing.holds
  Keel.holds Hull.holds Meter.holds Mission.holds StateCosts.holds

theorem survey_rank [Digit] {α I : Type} {V : Chapel} {u : Ultrafilter α} {U : Ultrafilter ℕ}
    {k : LogScale u} {a : α → Hour V I} {m : Ministry a U}
    (chosen : Digit.val = 2 ∨ Digit.val = 5)
    (big : ∀ i, 2 ≤ k.height i) (s : Survey k m) {P : PairGauge}
    (hp : Vec.Matches P) : Grid.RankTwo (s.hearth big).B P k := by
  have depth : CoverDepthLaw := coverDepthLaw_holds
  have rudder : Rudder := @Rudder.of_prerequisites
    (@Schanuel.EllipticReturn.ExistsLambda.of_estimates MixedTate.Elliptic.Weighted.assembled)
    Curves.FreeLine.assembled Ballast.holds
  exact rank_two rank_estimate chosen big s hp
end AbsoluteHodge.Bridge.K1
