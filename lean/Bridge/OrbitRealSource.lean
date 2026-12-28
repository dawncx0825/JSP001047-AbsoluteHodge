module
public import Bridge.OrbitRealSounds
public import Bridge.ScreenPPOutput

/-! A family of geometric line systems supplies all arithmetic torsors,
overlap compatibility, Archimedean charts and notes for comparison. -/
@[expose] public noncomputable section
set_option maxHeartbeats 700000
namespace AbsoluteHodge.Bridge.Disk
open Matrix Filter Topology
open OAI.NumberTheory.Transcendence PeriodBounds PeriodBounds.MarkedSystems
open PeriodBounds.HodgeBounds PeriodBounds.SchwarzBounds PP
open OAI.NumberTheory.Transcendence.Schanuel.MovingFlags
open DigitWindows LimitStates
variable [Digit]

structure LineSource (W : Hall) where
  C : Cage W
  I : Type
  [finiteI : Fintype I]
  [eqI : DecidableEq I]
  V : HodgeSystem Digit.val C.W I
  h : V.IntegralVariation 0
  g : C.Generates V
  hc : C.cusp
  hl : C.large

attribute [instance] LineSource.finiteI LineSource.eqI

namespace LineSource
variable {W : Hall} (s : LineSource W)

def ofBlock {C : Cage W} {I : Type} [Fintype I] [DecidableEq I]
    {V : HodgeSystem Digit.val C.W I} {U : HodgeSystem Digit.val W I}
    {T : C.TangentialMarking} (b : T.Block V U) : LineSource W :=
  ⟨C,I,V,b.tuning.waltz,b.generates,T.cusp,b.large⟩

def reel : ArithmeticSystem.TorsorFrame s.h.integral := s.h.integral.reel.some

def D := realBlock s.h s.g s.hc s.hl s.reel

def frames : s.D.Frames := realFrames s.h s.g s.hc s.hl s.reel

def chart : ArchChart s.D.brass := realChart s.h s.g s.h.polar.choose

theorem shown (U : Set W.Mark) : s.D.ShownOn U W.eval s.frames :=
  realShown s.h s.g s.hc s.hl s.reel U

theorem plays : ∀ᶠ N : ℕ in atTop, s.chart.Plays N :=
  chart_plays s.h s.g s.h.polar.choose_spec

variable {J : Type} [Fintype J] [DecidableEq J] (L : J → LineSource W)

abbrev blocks := fun j => (L j).D

abbrev family : ∀ j, (blocks L j).Frames := fun j => (L j).frames

abbrev charts : ArchCharts (chapel (blocks L)) := fun j => (L j).chart

theorem sounds {Z : Type} (b : MarkedOrbitBranch W Z) (j : J) :
    ∃ z, (hour (blocks L) (family L) b).Sounds j z :=
  ⟨homeNotes _ _ _ _ (L j).reel b.x,fun _ p =>
    notes_match (L j).h (L j).g (L j).hc (L j).hl (L j).reel b p⟩

universe v

variable [FullBand.Core] {n : Type} [Fintype n] [DecidableEq n]

def Supply (X : Screen W n) (N : ℕ) : Prop :=
  ∀ {Z : Type} [Finite Z] [Nonempty Z] {α lo hi : ℝ}, Window α lo hi →
    ∀ {S : Scale ℕ} {k : LogScale S.U} (b : ℕ → MarkedOrbitBranch W Z),
    ArithmeticScale S k → KEnv k (packetHours (blocks L) (family L) b) (charts L) N α →
    ∃ (O : Type v) (F : O → ∀ z, Device (packetHours (blocks L) (family L) b) k N hi z) (C : ℝ),
      0 < C ∧ Edged k Therm.front α (Device.seen F) ∧
      Device.Computable F (fun _ p => X.score S b p) lo C

theorem full {X : Screen W n} (ii : Complex.I ∈ W.E)
    {u : Ultrafilter ℕ} (hu : (u : Filter ℕ) ≤ atTop)
    (supply : ∀ᶠ N in atTop, Supply.{v} L X N) :
    ∀ᶠ N in atTop, FullAt u False PP.floor (fun _ : Unit => X) N := by
  have hp : ∀ᶠ N : ℕ in atTop, ∀ j, ((charts L) j).Plays N :=
    eventually_all.mpr (fun j => (L j).plays)
  filter_upwards [hp,eventually_ge_atTop 1,supply] with N hN hn hh
  exact full_of_output hu (blocks L) (family L) X ii (U := Set.univ) univ_mem
    (fun j => (L j).shown _) (charts L) hn hN (fun b _ => sounds L b) hh

end LineSource
end AbsoluteHodge.Bridge.Disk
