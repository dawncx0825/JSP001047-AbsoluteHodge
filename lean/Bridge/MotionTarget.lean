module
public import Bridge.CurveReadings
import OAI.NumberTheory.Transcendence.PeriodBounds.GeometricFamilies.VariationProofs
import OAI.NumberTheory.Transcendence.PeriodBounds.GeometricFamilies.CohomologyProofs
import OAI.NumberTheory.Transcendence.PeriodBounds.GeometricFamilies.FunctorialityProofs
import OAI.NumberTheory.Transcendence.PeriodBounds.GeometricFamilies.GeneratorsProofs

/-! Specialize the reduction to the actual cohomology, marking and connection
laws. Both statements below still require the two geometric readings. -/
public section
namespace AbsoluteHodge.Bridge
open OAI.NumberTheory.Transcendence PeriodBounds.GeometricFamilies

universe u

theorem lifts_of_joint (h : JointComparison) : HasLifts := by
  let := CohomologyFiberLaws.holds
  let := BettiMarkingLaws.holds
  let := MarkedGeneratorLaws.holds
  exact lifts_of_frames (frame_fixed FilteredConnectionAgreement.holds h)

theorem lifts_of_curves (h : CurveReadings.{u}) : HasLifts :=
  lifts_of_joint (joint_of_curves h)

theorem absolute_of_curves (h : CurveReadings.{u}) : JSP001047 :=
  absolute_of_lifts (lifts_of_curves h)

end AbsoluteHodge.Bridge

