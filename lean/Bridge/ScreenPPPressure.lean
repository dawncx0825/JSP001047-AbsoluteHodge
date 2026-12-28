module
public import Bridge.K1Grid
public import Bridge.ScreenPPThrottle
import Bridge.ScreenPPStart
import Bridge.ScreenPPSteam
import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.LevelThreeCurveResults
import OAI.NumberTheory.Transcendence.PeriodBounds.SweepEstimates.SlowClassProofs
import OAI.NumberTheory.Transcendence.PeriodBounds.SweepEstimates.ClampedSpeedsProofs
import OAI.NumberTheory.Transcendence.PeriodBounds.ThetaGates.CoincidenceBoundsProofs

/-! Every packet and every embedding uses the same speed bound. A common cusp exponent can be taken larger than all the stability thresholds. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.K1
open OAI.NumberTheory.Transcendence PeriodBounds HodgeBounds
open Schanuel.MovingFlags VolumeComparison PriceSelection Filter LimitStates
open SweepEstimates CuspComparison PP
open scoped Kinetic Compass Season Stoker Aura

attribute [local instance] OriginalSpaceLaws.holds FullBandLaws.holds
  Aura.holds Vec.Flat.holds Vec.Meter.holds SurfaceMetric.Triad.holds

variable [Digit] {V : Chapel} {Z : Type} {d : ℕ → Hour V Z} {U : Ultrafilter ℕ}
    {S : Scale ℕ} {k : LogScale S.U} {N : ℕ}

set_option maxHeartbeats 1100000 in
theorem grids_at {speed : ℕ → ℝ} (rate : WorksAt N Therm.front speed)
    (chosen : Digit.val = 2 ∨ Digit.val = 5) (trace : S.Trace k)
    (big : ∀ i, 2 ≤ k.height i) (free : (U : Filter ℕ) ≤ atTop) :
    ∃ G : Choices d U → ∀ z, ChartGrid d k N z, Grids free big G ∧
       ∀ m z, (G m z).speed = speed := by
  let := PP.thermal_start
  let := PP.thermal_theta
  obtain ⟨model⟩ := SurfaceMetric.Triad.reef
  cases S with
  | mk u w hw =>
    change LogScale u at k
    have eq : w = (asScale k).weight :=
      funext fun i => (trace.weight i).trans ((trace_asScale k big).weight i).symm
    change w = fun i => max 0 (Real.log (k.height i))⁻¹ at eq
    subst w
    have one (m : Choices d U) (z : Z) :
        ∃ G : ChartGrid (S := asScale k) d k N z, G.gauge = Vec.gauge ∧
          G.pick = (fun i => (m i).pick z) ∧
          G.arch = ((standard_survey (S := asScale k) (k := k) free big m z).hearth big).B.arena ∧ G.speed = speed := by
      let sv := standard_survey (S := asScale k) (k := k) free big m z
      let T := thermal_survey chosen big sv
      have spry (i) : (T.B.arena i).Spry := inferInstanceAs (T.fuel i).A.Spry
      obtain ⟨a,seed⟩ := T.ignites
      have hp : Vec.Matches Vec.gauge := Vec.Meter.canonical
      obtain ⟨_,ac⟩ := orbital_rates.across Therm.front.width
      have signs := Grid.Coincidence.signs_direct ThetaGates.CoincidenceEstimates.holds
        (ac T.B hp le_rfl) T.K
      obtain ⟨W,mark,built⟩ := rate T.B hp seed model (T.theta seed model)
        (survey_rank chosen big sv hp) signs
      let G : ChartGrid (S := asScale k) d k N z := {
        arch := T.B.arena
        pick := fun i => (m i).pick z
        W := W
        van := T.fervent
        spry := spry
        gauge := Vec.gauge
        speed := speed
        grid := built
        a := a
        seed := seed
        mark := mark
      }
      exact ⟨G,rfl,rfl,rfl,rfl⟩
    choose G good using one
    exact ⟨G,fun m z => ⟨(good m z).1,(good m z).2.1,(good m z).2.2.1⟩,
      fun m z => (good m z).2.2.2⟩

open FlagInterpolation

theorem uniform_grids
    (chosen : Digit.val = 2 ∨ Digit.val = 5) (trace : S.Trace k)
    (big : ∀ i, 2 ≤ k.height i) (hn : 1 ≤ N) (free : (U : Filter ℕ) ≤ atTop)
    (E : ArchCharts V) (hi lo : ℝ) :
    ∃ (G : Choices d U → ∀ z, ChartGrid d k N z) (C : ℝ), Grids free big G ∧
      0 < C ∧ ∀ w : Device.World (ChartGrid.devices E G hi) lo, w.tint.c < C := by
  obtain ⟨speed,rate⟩ := common_speed inside_front hn
  obtain ⟨G,gr,ok⟩ := grids_at (d := d) rate chosen trace big free
  obtain ⟨C,hC⟩ := exists_gt (max 0 (nonnegativeSpeed speed))
  refine ⟨G,C,gr,(le_max_left ..).trans_lt hC,?_⟩
  rintro ⟨z,dev,⟨m,rfl⟩,_⟩
  change nonnegativeSpeed (G m z).speed < C
  rw [ok]
  exact (le_max_right ..).trans_lt hC

end AbsoluteHodge.Bridge.K1
