module
public import Bridge.HodgeCusp
public import Bridge.HodgeSubquotient
import OAI.NumberTheory.Transcendence.PeriodBounds.FlagInterpolation.OrientationComparisonProofs

/-! Recover the whole profile condition for a given geometric hidden system. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.RankTest
open Filter Matrix Disk Disk.LineSource OrbitFrame
open OAI.NumberTheory.Transcendence PeriodBounds PeriodBounds.MarkedSystems
open PeriodBounds.HodgeBounds PeriodBounds.SchwarzBounds PP
open Schanuel.MovingFlags LimitStates FlagInterpolation IteratedPeriods.Monodromy
open ArithmeticOrbits
attribute [local instance] binary Arena.Facts.holds FullBand.Core.holds
set_option maxHeartbeats 1400000
variable {W : Hall} {I : Type} [Fintype I] [DecidableEq I]
    {s : LineSource W} {T : s.C.TangentialMarking} {U : HodgeSystem 2 W s.I}
    {w : s.I → ℤ} {Y : HodgeSystem 2 W (Option I)}

theorem passes (h : T.Tuning 0 s.V U)
    (aw : AdaptedWeight (U.fiber W.zero) w) (y : Y.Integral)
    (ay : AdaptedWeight (Y.fiber W.zero) 0)
    (hidden : Y.Hidden U (T.mon s.V.toArithmeticSystem)) :
    ∀ᶠ N in atTop, PassProfile s T U w Y y N := by
  let := FullBand.Lens.holds
  let := FullBand.Nesting.holds
  obtain ⟨m,fi,de,⟨P⟩⟩ := limit_present h hidden
  have a := tuning_integral h
  have ha := tuning_horizontal h
  have hx := ha.mono P.hf
  filter_upwards [weight_fit a w ha,weight_fit P.integral P.v hx,weight_fit y 0 (hx.epi P.hq)]
    with N fa fx fy
  intro S k tr b cl p t C _ _ st
  let z := ray k C (fun _ => 0)
  have el : logarithm (T.monC s.V) = generator (inertiaZ T) :=
    congrArg _ (inertiaZ_C T).symm
  unfold orbitFlag at st
  rw [el] at st
  exact flow_subquotient P.integral a p z t y P.basis aw ay P.f P.q P.hf P.hq ha
    (inertia_lower h aw) P.wind P.kill tr cl fx fa fy st

theorem diagonal_of_line (line : LineData Y s) (y : Y.Integral)
    (ay : AdaptedWeight (Y.fiber W.zero) 0) :
    ∀ᶠ N in atTop, DiagonalGrid (fun _ : Unit => s) (weightScreen Y y 0) N := by
  obtain ⟨⟨T,U,w,h,aw,hidden⟩,_⟩ := line
  exact (passes h aw y ay hidden).mono fun _ e => diagonal_of_transfer h aw y e

#print axioms passes
#print axioms diagonal_of_line
end AbsoluteHodge.Bridge.RankTest
