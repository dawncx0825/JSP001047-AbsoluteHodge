module
public import Bridge.CurveReadings
public import Bridge.GridEdged

/-! Specialization to the score of an actual marked family. All deposits
are taken from the given charts. The two remaining tests are arithmetic
preparation of the circuits and computation of the target score. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.Disk.LineSource
open Filter
open OAI.NumberTheory.Transcendence PeriodBounds PeriodBounds.MarkedSystems
open PeriodBounds.HodgeBounds FourierGates PeriodBounds.SchwarzBounds PP K1
open Schanuel.MovingFlags DigitWindows LimitStates

attribute [local instance] FieldComparison.CentroidCosts.holds Arena.Facts.holds
  StateSpace.CoreLaw.holds FullBand.Core.holds ResidueTerms.Claims.holds stock
variable [Digit] [OriginalSpaceLaws] {W : Hall} {J n : Type} [Fintype J] [DecidableEq J]
  [Fintype n] [DecidableEq n] (L : J → LineSource W) (X : Screen W n)

def Readable (N : ℕ) : Prop :=
  ∀ {Z : Type} [Finite Z] [Nonempty Z] {α lo hi : ℝ}, Window α lo hi →
    ∀ {S : Scale ℕ} {k : LogScale S.U} (b : ℕ → MarkedOrbitBranch W Z),
    ArithmeticScale S k → KEnv k (packetHours (blocks L) (family L) b) (charts L) N α →
    let d := packetHours (blocks L) (family L) b
    ∃ (G : Choices d (Ultrafilter.of atTop) → ∀ z, ChartGrid d k N z) (C : ℝ),
      0 < C ∧ Circuits k Therm.front (Device.seen (ChartGrid.devices (charts L) G hi)) α ∧
        Device.Computable (ChartGrid.devices (charts L) G hi) (fun _ p => X.score S b p) lo C

theorem supply [PeriodBounds.FlagTests.Optics] [ArrayRecovery]
    (h : ∀ᶠ N in atTop, Readable L X N) : ∀ᶠ N in atTop, Supply.{1} L X N := by
  have hp : ∀ᶠ N : ℕ in atTop, ∀ j, ((charts L) j).Plays N :=
    eventually_all.mpr (fun j => (L j).plays)
  filter_upwards [hp,h] with N plays hh
  intro Z _ _ α lo hi win S k b scale env
  obtain ⟨G,C,hc,c,compute⟩ := hh win b scale env
  exact ⟨_,ChartGrid.devices (charts L) G hi,C,hc,ChartGrid.from_circuits (Ultrafilter.of_le _) scale.tr (charts L) plays G c,compute⟩

end AbsoluteHodge.Bridge.Disk.LineSource

