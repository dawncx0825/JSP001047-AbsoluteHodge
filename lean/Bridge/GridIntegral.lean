module
public import Bridge.ScreenPPAdapted
public import Bridge.ScreenPPOrbitTotal
public import Bridge.ScreenPPOrbitCenter
public import Bridge.GridActual

/-! Integral extraction over the generic marked point. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.Disk.LineSource
open Filter Matrix
open OAI.NumberTheory.Transcendence PeriodBounds PeriodBounds.MarkedSystems
open PeriodBounds.HodgeBounds FourierGates PeriodBounds.SchwarzBounds PP K1
open Schanuel.MovingFlags DigitWindows LimitStates FlagInterpolation SurfaceEnergy Device Topology
open OrbitFrame ArithmeticOrbits

attribute [local instance] binary FullBand.Core.holds
variable {W : Hall} {s : LineSource W}
    {T : s.C.TangentialMarking} {U : HodgeSystem 2 W s.I}
    {n : Type} [Fintype n] [DecidableEq n] {Y : HodgeSystem 2 W n}
theorem limit_present (h : T.Tuning 0 s.V U)
    (hY : Y.Hidden U (T.mon s.V.toArithmeticSystem)) :
    ∃ (k : Type) (_ : Fintype k) (_ : DecidableEq k), Nonempty (Presentation Y U (inertiaZ T) k) := by
  obtain ⟨k,i,q,p⟩ := hY
  refine ⟨k,_,_,present (tuning_integral h) (i := i) (q := q) ?_⟩
  rwa [show GeneralLinearGroup.map (Int.castRingHom ℚ) (inertiaZ T) =
    T.mon s.V.toArithmeticSystem from inertiaZ_up T]

end AbsoluteHodge.Bridge.Disk.LineSource
