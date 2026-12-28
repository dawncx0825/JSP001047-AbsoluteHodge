module
public import Bridge.ScreenPPSparks
import OAI.NumberTheory.Transcendence.PeriodBounds.CuspComparison.UniformSeedsProofs
import OAI.NumberTheory.Transcendence.PeriodBounds.GateCosts.PhaseMeterProofs

/-! The actual thermal input and calibrated phase costs supply an activated seed. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.PP
open OAI.NumberTheory.Transcendence.PeriodBounds
open CuspComparison

theorem thermal_start : ThetaInputLaws :=
  @thermal_seed Beacons.holds GateCosts.PhaseCostControl.holds

end AbsoluteHodge.Bridge.PP
