module
public import Bridge.K1DeviceFrame
public import Bridge.HodgeSurveyGrid
import Bridge.K1Inputs
import OAI.NumberTheory.Transcendence.PeriodBounds.SchwarzBounds.PositiveFormulas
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

open FlagInterpolation
theorem uniform_framed [Finite Z] [Nonempty Z] [T2Space V.T]
    (chosen : Digit.val = 2 ∨ Digit.val = 5) (trace : S.Trace k)
    (free : (U : Filter ℕ) ≤ atTop) (E : ArchCharts V) (hi lo : ℝ)
    {α : ℝ} (env : KEnv k d E N α) :
    ∃ (G : Choices d U → ∀ z, ChartGrid d k N z) (C : ℝ), Grids free env.big G ∧
      Framed k Therm.front α (Device.seen (ChartGrid.devices E G hi)) ∧
      0 < C ∧ ∀ w : Device.World (ChartGrid.devices E G hi) lo, w.tint.c < C := by
  obtain ⟨speed,rate⟩ := common_speed inside_front env.size
  obtain ⟨G,gr,ok⟩ := grids_at (d := d) rate chosen trace env.big free
  obtain ⟨C,hC⟩ := exists_gt (max 0 (nonnegativeSpeed speed))
  refine ⟨G,C,gr,framed_devices chosen trace env gr ok hi,(le_max_left ..).trans_lt hC,?_⟩
  rintro ⟨z,dev,⟨m,rfl⟩,_⟩
  change nonnegativeSpeed (G m z).speed < C
  rw [ok]
  exact (le_max_right ..).trans_lt hC

end AbsoluteHodge.Bridge.K1

namespace AbsoluteHodge.Bridge.RankTest
open Filter Disk Disk.LineSource OrbitFrame Isolate OAI.NumberTheory.Transcendence.PeriodBounds.ArithmeticOrbits
open OAI.NumberTheory.Transcendence PeriodBounds PeriodBounds.MarkedSystems
open PeriodBounds.HodgeBounds FourierGates PeriodBounds.SchwarzBounds PP K1
open Schanuel.MovingFlags DigitWindows LimitStates FlagInterpolation SurfaceEnergy Device Topology

attribute [local instance] binary FieldComparison.CentroidCosts.holds Arena.Facts.holds
  StateSpace.CoreLaw.holds FullBand.Core.holds ResidueTerms.Claims.holds stock OriginalSpaceLaws.holds
  K1.flag_optics K1.array_recovery
variable {W : Hall} {J I : Type} [Fintype J] [DecidableEq J] [Fintype I] [DecidableEq I]
    (L : J → LineSource W) (X : Screen W (Option I))

local notation "labels" => Option (Fin 1)
local notation "u₀" => Ultrafilter.of (atTop : Filter ℕ)

set_option maxHeartbeats 1800000 in
theorem chosen_coarse (ii : Complex.I ∈ W.E)
    {N : ℕ} {α lo hi : ℝ} (win : Window α lo hi)
    (plays : ∀ j, ((charts L) j).Plays N) (hn : 1 ≤ N)
    (center : CenterReady L X N) :
    DoubleComparisonAt PP.floor (fun _ : Unit => X) N Bool α lo hi := by
  intro τ _ v hv
  let U : Set W.Mark := Set.univ
  have hU : U ∈ 𝓝 W.zero := Filter.univ_mem
  let : T2Space (chapel (blocks L)).T := mark_hausdorff W
  refine ⟨U,hU,0,1,le_rfl,fun _ => u₀,fun _ => Ultrafilter.of_le _,?_⟩
  intro S k b sch _ T _ q s _ query
  have env := environment (blocks L) (family L) ii hv win (Ultrafilter.of_le _) sch hU
    (fun j => (L j).shown U) (Eventually.of_forall fun i => sounds L (b i)) (charts L) hn plays
  obtain ⟨G,R,gr,frame,_,bound⟩ := uniform_framed (d := packetHours (blocks L) (family L) b)
    (.inl rfl) sch.scale.tr (Ultrafilter.of_le (atTop : Filter ℕ)) (charts L) hi lo env
  obtain ⟨C,pos,atc⟩ := center Bool win v sch env G gr ⟨R,bound⟩
  let D := ChartGrid.devices (charts L) G hi
  exact Device.compare_output D (fun _ p => X.score S b p) sch.scale.tr win pos
    frame (atc.compute sch.scale.tr)
    q (fun d => (DoubleTestCriterion.of_prerequisites (query d)).1)

set_option maxHeartbeats 1800000 in
theorem chosen_pair {s : LineSource W} {T : s.C.TangentialMarking} {U : HodgeSystem 2 W s.I}
    {w : s.I → ℤ} {Y : HodgeSystem 2 W (Option I)} (ii : Complex.I ∈ W.E) (weights : I → ℤ)
    {N : ℕ} (plays : ∀ j, ((charts (fun _ : Unit => s)) j).Plays N) (hn : 1 ≤ N)
    {y : Y.Integral} (center : CenterReady (fun _ : Unit => s) (weightScreen Y y 0) N)
    (h : T.Tuning 0 s.V U) (aw : AdaptedWeight (U.fiber W.zero) w)
    (pass : PassProfile s T U w Y y N) :
    PairAt (weightScreen Y y 0) N weights := by
  intro α lo hi win τ _ v hv
  let L := fun _ : Unit => s
  let X := weightScreen Y y 0
  let V : Set W.Mark := Set.univ
  have hV : V ∈ 𝓝 W.zero := Filter.univ_mem
  let : T2Space (chapel (blocks L)).T := mark_hausdorff W
  refine ⟨u₀,Ultrafilter.of_le _,V,hV,0,?_⟩
  intro S k b sch
  have env := environment (blocks L) (family L) ii hv win (Ultrafilter.of_le _) sch hV
    (fun j => (L j).shown V) (Eventually.of_forall fun i => sounds L (b i)) (charts L) hn plays
  obtain ⟨G,C,gr,frame,hC,bd⟩ := uniform_framed (d := packetHours (blocks L) (family L) b)
    (.inl rfl) sch.scale.tr (Ultrafilter.of_le (atTop : Filter ℕ)) (charts L) hi lo env
  have cl : MarkedOrbitBranch.Clusters S.U b := by
    rw [sch.ultra]
    exact fun u hu => Filter.Eventually.filter_mono (Ultrafilter.of_le _) (sch.cluster u hu)
  let D := ChartGrid.devices (charts L) G hi
  have prof : AtLabel D (fun _ p => X.score S b p) lo (some 0) := by
    intro m
    refine ⟨∅,Set.countable_empty,?_⟩
    intro β hb _ inside safe
    let a := (G m (some 0)).device (charts L) hi
    let p : World (ChartGrid.devices (charts L) G hi) lo :=
      ⟨some 0,a,⟨m,rfl⟩,β,inside,hb,safe,fun _ => β,fun _ => ⟨hb.1.le,hb.2.le⟩,tendsto_const_nhds⟩
    exact pass sch.scale.tr cl a.pick p.tint C hC (bd p)
      (orbit_standard L () (T := T) (U := U) (w := w) (hi := hi) h aw sch.scale.tr hC env cl
        gr m (some 0) inside safe (bd p) (fun _ => 0))
  obtain ⟨R,pos,atc⟩ := center labels win v sch env G gr ⟨C,bd⟩
  intro branch _ d _ box
  obtain ⟨A,st,eq⟩ := select_label D (fun _ p => X.score S b p) sch.scale.tr win pos
    frame (atc.compute sch.scale.tr) prof
    (scalarTest S (middle branch) weights) (scalarTest_ok box weights)
  exact ⟨A,st,fun i => eq i none⟩

#print axioms uniform_framed
#print axioms chosen_coarse
#print axioms chosen_pair
end AbsoluteHodge.Bridge.RankTest
