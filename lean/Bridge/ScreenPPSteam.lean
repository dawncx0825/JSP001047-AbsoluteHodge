module
public import OAI.NumberTheory.Transcendence.PeriodBounds.CuspComparison.ThetaActivation
import OAI.NumberTheory.Transcendence.PeriodBounds.CuspComparison.BandIdentification
import OAI.NumberTheory.Transcendence.PeriodBounds.CuspComparison.Comparison
import OAI.NumberTheory.Transcendence.PeriodBounds.CuspComparison.TensorPowers
import OAI.NumberTheory.Transcendence.PeriodBounds.CuspComparison.Lamp.FieldTransportProofs
import OAI.NumberTheory.Transcendence.PeriodBounds.CuspComparison.Noon.BandCoordinatesProofs
import OAI.NumberTheory.Transcendence.PeriodBounds.CuspComparison.ThetaInputProofs
import OAI.NumberTheory.Transcendence.PeriodBounds.CuspComparison.UniformVisibilityProofs
import OAI.NumberTheory.Transcendence.PeriodBounds.CuspComparison.ClassicalReadingsProofs
import OAI.NumberTheory.Transcendence.PeriodBounds.SweepEstimates.ThetaHeat
import OAI.NumberTheory.Transcendence.PeriodBounds.SweepEstimates.ClampedSpeedsProofs
import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.EnergyBoundsProofs
import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.LevelThreeCurveResults
import OAI.NumberTheory.Transcendence.PeriodBounds.ThetaGates.TorusGridsProofs
import OAI.NumberTheory.Transcendence.PeriodBounds.ThetaGates.ArithmeticCorrectionsProofs
import OAI.NumberTheory.Transcendence.PeriodBounds.Arena.CalculusProofs
import OAI.NumberTheory.Transcendence.PeriodBounds.LawsProofs

/-! Establish the theta comparison for all thermal sequences. Use the measured activation frames, cusp comparison and the heat flow estimates. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.PP
open OAI.NumberTheory.Transcendence.PeriodBounds
open CuspComparison SweepEstimates

attribute [local instance] StateLaws.holds Arena.Facts.holds QueryActionLaws.holds
  Lamp.CuspTransport.holds Noon.Pipes.holds Stamp.Press.holds ArenaPricing.holds
  StateCosts.holds Boiler.holds SurfaceMetric.Triad.holds ThetaGates.TorusGridLaws.holds
  ThetaGates.LatticeExcursions.holds

theorem thermal_theta : ThetaConsequence := by
  let := Noon.ActivationFrameLaws.of_prerequisites Glow.holds Postmark.holds
  let := Noon.HodgeEstimate.of_prerequisites
  let := Dawn.of_prerequisites
  exact Steam.thetaConsequence_holds (Steam.of_prerequisites Glow.holds)

end AbsoluteHodge.Bridge.PP
