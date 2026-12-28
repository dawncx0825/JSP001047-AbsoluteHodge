module
public import Bridge.K1Rank
public import Bridge.GridDevice
public import Bridge.ScreenPPForge
public import Bridge.ScreenPPTrace
public import OAI.NumberTheory.Transcendence.PeriodBounds.CuspComparison.ThetaActivation

/-! Grid data on the actual thermal batch. Encodings and embeddings
are taken from the same packet choices as the arithmetic comparisons. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.K1
open OAI.NumberTheory.Transcendence PeriodBounds HodgeBounds
open Schanuel.MovingFlags VolumeComparison PriceSelection Filter LimitStates
open SweepEstimates CuspComparison PP
open scoped Kinetic Compass Season Stoker Aura
attribute [local instance] OriginalSpaceLaws.holds FullBandLaws.holds

variable [Digit] {V : Chapel} {Z : Type} {d : ℕ → Hour V Z} {U : Ultrafilter ℕ}
    {S : Scale ℕ} {k : LogScale S.U} {N : ℕ}

abbrev standard_survey (free : (U : Filter ℕ) ≤ atTop)
    (big : ∀ i, 2 ≤ k.height i) (m : Ministry d U) (z : Z) : Survey k m :=
  Survey.standard m (fun _ => z) (fun i => Wick.simple (one_le_two.trans (big i)) free)
    (fun _ => ThermalInput.regular _)

omit [Digit] in
lemma inside_front : Inside Therm.front :=
  ⟨by norm_num [Therm.front],by norm_num [Therm.width,Therm.front],by norm_num [Therm.front]⟩

variable [Aura] [Vec.Flat] [ThetaInputLaws] [ThetaConsequence]

set_option maxHeartbeats 1100000 in
theorem grid_from_survey
    (model : SurfaceMetric.LevelThreeModel) (cost : ThetaGates.CoincidenceEstimates)
    (chosen : Digit.val = 2 ∨ Digit.val = 5) (trace : S.Trace k)
    (big : ∀ i, 2 ≤ k.height i) (hn : 1 ≤ N) (m : Ministry d U) (z : Z)
    (sv : Survey k m)
    (rank : Grid.RankTwo (sv.hearth big).B Vec.gauge k) :
    ∃ G : ChartGrid d k N z, G.gauge = Vec.gauge ∧
       G.pick = (fun i => (m i).pick z) ∧ G.arch = (sv.hearth big).B.arena := by
  cases S with
  | mk u w hw =>
    change LogScale u at k
    have eq : w = (asScale k).weight :=
      funext fun i => (trace.weight i).trans ((trace_asScale k big).weight i).symm
    change w = fun i => max 0 (Real.log (k.height i))⁻¹ at eq
    subst w
    let T := thermal_survey chosen big sv
    have spry (i) : (T.B.arena i).Spry := inferInstanceAs (T.fuel i).A.Spry
    obtain ⟨a,seed⟩ := T.ignites
    have hp : Vec.Matches Vec.gauge := Vec.Meter.canonical
    obtain ⟨_,ac⟩ := orbital_rates.across Therm.front.width
    have signs := Grid.Coincidence.signs_direct cost (ac T.B hp le_rfl) T.K
    obtain ⟨speed,b,W,mark,built,_⟩ :=
      forge hp (traced_seed seed) model (T.theta seed model) inside_front hn rank signs
    let G : ChartGrid d k N z := {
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
    exact ⟨G,rfl,rfl,rfl⟩

end AbsoluteHodge.Bridge.K1
