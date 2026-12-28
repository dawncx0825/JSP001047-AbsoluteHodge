module
public import Bridge.HodgeSelection
public import Bridge.HodgeFine
public import Bridge.GridSeed
import Bridge.K1Inputs

/-! A single profiled label on a bounded family of packet grids suffices.
The two numerical answers come from the arithmetic casts. -/
@[expose] public noncomputable section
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

def DiagonalGrid (N : ℕ) : Prop :=
  ∀ {α lo hi : ℝ}, Window α lo hi →
    ∀ {τ : Type} [Fintype τ] (v : τ → W.A), Algebra.adjoin W.E (Set.range v) = ⊤ →
    ∀ {U : Set W.Mark} {r : ℝ} {S : Scale ℕ} {k : LogScale S.U}
      {b : ℕ → MarkedOrbitBranch W labels}, Scheduled u₀ v α U r S k b →
    ∀ env : KEnv k (packetHours (blocks L) (family L) b) (charts L) N α,
    let d := packetHours (blocks L) (family L) b
    ∃ G : Choices d u₀ → ∀ z, ChartGrid d k N z,
      let D := ChartGrid.devices (charts L) G hi
      Grids (Ultrafilter.of_le _) env.big G ∧
      (∃ R : ℝ, ∀ w : World D lo, w.tint.c < R) ∧
      AtLabel D (fun _ p => X.score S b p) lo (some 0)

set_option maxHeartbeats 1800000 in
theorem grid_pair (ii : Complex.I ∈ W.E) (w : I → ℤ)
    (t : ∀ᶠ N in atTop, Tested L X N u₀)
    (ready : ∃ᶠ N in atTop, DiagonalGrid L X N) :
    ∃ᶠ N in atTop, PairAt X N w := by
  have hp : ∀ᶠ N : ℕ in atTop, ∀ j, ((charts L) j).Plays N :=
    eventually_all.mpr (fun j => (L j).plays)
  refine (ready.and_eventually (hp.and ((eventually_ge_atTop 1).and t))).mono ?_
  rintro N ⟨dg,plays,hn,test⟩ α lo hi win τ _ v hv
  obtain ⟨U,hU,r,run⟩ := test labels win v hv
  refine ⟨u₀,Ultrafilter.of_le _,U,hU,r,?_⟩
  intro S k b sch
  have env := environment (blocks L) (family L) ii hv win (Ultrafilter.of_le _) sch hU
    (fun j => (L j).shown U) (Eventually.of_forall fun i => sounds L (b i)) (charts L) hn plays
  obtain ⟨G,gr,bound,prof⟩ := dg win v hv sch env
  obtain ⟨pre,C,pos,atc⟩ := run sch env G gr bound
  let D := ChartGrid.devices (charts L) G hi
  have edges : Edged k Therm.front α (Device.seen D) :=
    ChartGrid.from_post (Ultrafilter.of_le _) sch.scale.tr (charts L) plays G
      (pre.measured sch.scale.tr env.plays)
  intro s _ d _ box
  obtain ⟨A,st,eq⟩ := select_label D (fun _ p => X.score S b p) sch.scale.tr win pos
    (framed_of_edged edges) (atc.compute sch.scale.tr) prof
    (scalarTest S (middle s) w) (scalarTest_ok box w)
  exact ⟨A,st,fun i => eq i none⟩

#print axioms grid_pair
end AbsoluteHodge.Bridge.RankTest
