module
public import Bridge.K1Array
public import Bridge.K1Optics
import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.JetCost.InterpolationLawsProofs
import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.JetCost.UniformDiskBoundsProofs
import OAI.NumberTheory.Transcendence.PeriodBounds.DiskInterpolationProofs
import OAI.NumberTheory.Transcendence.PeriodBounds.Crossing.CyclicCrossingProofs

/-! The conditional arithmetic interfaces are supplied without adding
global instances to the geometric development. -/
public section
namespace AbsoluteHodge.Bridge.K1
open OAI.NumberTheory.Transcendence PeriodBounds HodgeBounds FourierGates VolumeComparison
open SurfaceEnergy JetCost

theorem flag_optics : PeriodBounds.FlagTests.Optics :=
  @optics OperatorBounds.holds

theorem array_recovery : ArrayRecovery := by
  have h1 : InterpolationSystem := InterpolationSystem.holds
  have breeze : JetCost.Breeze :=
    JetCost.Breeze.of_prerequisites InterpolationSystem.holds
      TranslatedPoints.holds ScoreVariables.holds.{1} Water.holds.{1}
  apply array breeze
  intro o c s t Y _ _ A ha
  simpa only [TensorArrays.fuel, Nat.cast_mul] using
    TensorArrays.Quotation.of_prerequisites.panel o c s t A ha

end AbsoluteHodge.Bridge.K1
