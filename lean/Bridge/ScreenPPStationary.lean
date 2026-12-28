module
public import Bridge.ScreenPPSequence
public import Bridge.GridPost

/-! Extract a geometric boundary criterion for Hodge and transported algebraic flags on the scheduled packets. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.Disk.LineSource
open Filter
open OAI.NumberTheory.Transcendence PeriodBounds PeriodBounds.MarkedSystems
open PeriodBounds.HodgeBounds FourierGates PeriodBounds.SchwarzBounds PP K1
open Schanuel.MovingFlags DigitWindows LimitStates FlagInterpolation SurfaceEnergy Device Topology

attribute [local instance] FieldComparison.CentroidCosts.holds Arena.Facts.holds
  StateSpace.CoreLaw.holds FullBand.Core.holds ResidueTerms.Claims.holds stock OriginalSpaceLaws.holds
variable [Digit] {W : Hall} {J n : Type} [Fintype J] [DecidableEq J]
  [Fintype n] [DecidableEq n] (L : J → LineSource W) (X : Screen W n)

def CenterTest (N : ℕ) (f : Ultrafilter ℕ) : Prop :=
  ∀ (Z : Type) [Finite Z] [Nonempty Z] {α lo hi : ℝ}, Window α lo hi →
    ∀ {τ : Type} [Fintype τ] (v : τ → W.A), Algebra.adjoin W.E (Set.range v) = ⊤ →
    ∃ U ∈ 𝓝 W.zero, ∃ r,
    ∀ {S : Scale ℕ} {k : LogScale S.U} {b : ℕ → MarkedOrbitBranch W Z},
    Scheduled f v α U r S k b →
    KEnv k (packetHours (blocks L) (family L) b) (charts L) N α →
    let d := packetHours (blocks L) (family L) b
    ∃ (G : Choices d (Ultrafilter.of atTop) → ∀ z, ChartGrid d k N z) (C : ℝ),
      let D := ChartGrid.devices (charts L) G hi
      0 < C ∧ K1.Post.Measured k Therm.front (Device.seen D) α ∧
      AtCenter D lo C (fun _ p => X.score S b p)

set_option maxHeartbeats 850000 in
theorem full_center [PeriodBounds.FlagTests.Optics] [ArrayRecovery]
    {f : Ultrafilter ℕ} (hu : (f : Filter ℕ) ≤ atTop)
    (ii : Complex.I ∈ W.E) (t : ∀ᶠ N in atTop, CenterTest L X N f) :
    ∀ᶠ N in atTop, FullAt f False PP.floor (fun _ : Unit => X) N := by
  have hp : ∀ᶠ N : ℕ in atTop, ∀ j, ((charts L) j).Plays N :=
    eventually_all.mpr (fun j => (L j).plays)
  filter_upwards [hp,eventually_ge_atTop 1,t] with N plays hn test
  intro Z _ _ α lo hi win τ _ v hv
  obtain ⟨U,hU,r,run⟩ := test Z win v hv
  refine ⟨U,hU,r,?_⟩
  intro S k b sch
  have env := environment (blocks L) (family L) ii hv win hu sch hU (fun j => (L j).shown U)
    (Eventually.of_forall fun i => sounds L (b i)) (charts L) hn plays
  obtain ⟨G,C,hc,raw,ok⟩ := run sch env
  let D := ChartGrid.devices (charts L) G hi
  have edges : Edged k Therm.front α (Device.seen D) :=
    ChartGrid.from_post (Ultrafilter.of_le _) sch.scale.tr (charts L) plays G raw
  intro B _ q hq
  exact Device.compare_output D (fun _ p => X.score S b p) sch.scale.tr win hc
    (framed_of_edged edges) (ok.compute sch.scale.tr) q hq

variable {L X} {Z : Type} {S : Scale ℕ} {k : LogScale S.U}
    {b : ℕ → MarkedOrbitBranch W Z} {N : ℕ} {lo hi C : ℝ} {u : Ultrafilter ℕ}
    {G : Choices (packetHours (blocks L) (family L) b) u →
      ∀ z, ChartGrid (packetHours (blocks L) (family L) b) k N z}
    [DiskErrorBound.{0,1}] [StateCosts] [Vec.Meter] [Vec.Density]

local notation "Devices" => ChartGrid.devices (charts L) G hi

theorem specialize (tr : S.Trace k) (cl : MarkedOrbitBranch.Clusters S.U b)
    (fits : X.Fits N) (moves : ∀ m z, Vec.Matches (G m z).gauge)
    (read : Admits Devices lo C (fun _ p => X.score S b p)) :
    AtCenter Devices lo C (fun _ p => X.score S b p) := by
  obtain ⟨M,hM⟩ := inScale_some X.wt
  exact read.specialize tr moves (fun w => reference_fit X fits cl w.dev.pick) (fun _ => hM)

theorem fixed_center (tr : S.Trace k) (cl : MarkedOrbitBranch.Clusters S.U b)
    (fits : X.Fits N) (motion : OrbitFrame.Moves X.F)
    (moves : ∀ m z, Vec.Matches (G m z).gauge)
    (edge : Border (fun p : Rotations Devices lo C => X.score S b p.1.dev.pick)) :
    AtCenter Devices lo C (fun _ p => X.score S b p) :=
  specialize tr cl fits moves (admits_still fits motion cl edge)

end AbsoluteHodge.Bridge.Disk.LineSource
