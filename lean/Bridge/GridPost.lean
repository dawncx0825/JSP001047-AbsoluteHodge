module
public import Bridge.GridSchedule
public import Bridge.K1Post

/-! Scheduled testing with bounds valid eventually for each assignment. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.PP
open OAI.NumberTheory.Transcendence PeriodBounds HodgeBounds FourierGates Filter
open Schanuel ShiftedLattice MovingFlags VolumeComparison PriceSelection
open SchwarzBounds LimitStates MarkedSystems K1
attribute [local instance] FieldComparison.CentroidCosts.holds JointSelection.of_prerequisites
  Arena.Facts.holds StateSpace.CoreLaw.holds FullBand.Core.holds ResidueTerms.Claims.holds stock

variable [Digit] {V : Chapel} {Z : Type} [Finite Z] {d : ℕ → Hour V Z}
    {u : Ultrafilter ℕ} {S : Scale ℕ} {k : LogScale S.U} {N : ℕ} {hi α : ℝ}

namespace ChartGrid
set_option maxHeartbeats 750000 in
theorem from_post [OriginalSpaceLaws] [PeriodBounds.FlagTests.Optics] [ArrayRecovery]
    (free : (u : Filter ℕ) ≤ atTop) (tr : S.Trace k)
    (E : ArchCharts V) (plays : ∀ j, (E j).Plays N)
    (G : Choices d u → ∀ z, ChartGrid d k N z)
    (c : Post.Measured k Therm.front (Device.seen (devices E G hi)) α) :
    Edged k Therm.front α (Device.seen (devices E G hi)) := by
  refine Post.edged (tickets d free) k Therm.front (Device.seen (devices E G hi)) tr.large ?_ ?_
    (Post.of_probes _ _ _ _ (Post.probes_of_jobs _ _ _ free (Post.preparation_of_circuits _ _ _
      (Post.circuits_of_measurements uniform_clip c))))
  · exact sub_nonneg.mpr Therm.front_lt.le
  · rintro m v ⟨z,rfl⟩ a r
    exact (profile (hi := hi) (G m z) E tr plays).quiet tr.large a r

end ChartGrid
end AbsoluteHodge.Bridge.PP

namespace AbsoluteHodge.Bridge.Disk.LineSource
open Filter
open OAI.NumberTheory.Transcendence PeriodBounds PeriodBounds.MarkedSystems
open PeriodBounds.HodgeBounds FourierGates PeriodBounds.SchwarzBounds PP K1
open Schanuel.MovingFlags DigitWindows LimitStates

attribute [local instance] FieldComparison.CentroidCosts.holds Arena.Facts.holds
  StateSpace.CoreLaw.holds FullBand.Core.holds ResidueTerms.Claims.holds stock OriginalSpaceLaws.holds
variable [Digit] {W : Hall} {J n : Type} [Fintype J] [DecidableEq J]
  [Fintype n] [DecidableEq n] (L : J → LineSource W) (X : Screen W n)


open FlagInterpolation SurfaceEnergy Device Topology

def PostBoundaryTest (N : ℕ) (f : Ultrafilter ℕ) : Prop :=
  ∀ (Z : Type) [Finite Z] [Nonempty Z] {α lo hi : ℝ}, Window α lo hi →
    ∀ {τ : Type} [Fintype τ] (v : τ → W.A), Algebra.adjoin W.E (Set.range v) = ⊤ →
    ∃ U ∈ 𝓝 W.zero, ∃ r,
    ∀ {S : Scale ℕ} {k : LogScale S.U} {b : ℕ → MarkedOrbitBranch W Z},
    Scheduled f v α U r S k b →
    KEnv k (packetHours (blocks L) (family L) b) (charts L) N α →
    let d := packetHours (blocks L) (family L) b
    let x : Output d S n := fun _ p => X.score S b p
    ∃ (G : Choices d (Ultrafilter.of atTop) → ∀ z, ChartGrid d k N z) (C B : ℝ),
      let D := ChartGrid.devices (charts L) G hi
      0 < C ∧ K1.Post.Measured k Therm.front (Device.seen D) α ∧
      (∀ m z, Vec.Matches (G m z).gauge) ∧
      ∃ A : World D lo → ℕ → ℂ → Tape ℂ n,
        (∀ w, Scene S.U N (A w)) ∧
        (∀ w, fuse S.U (fun i => A w i 0) = (w.output x).F) ∧
        ∀ R : ℕ → Region, ∀ [S.Brief R] {u : ℝ}, B ≤ u → S.Box R (-u) u →
          (staging D lo C).Pre (fun p =>
            p.1.tint.reading (slice (p.1.output x) (A p.1) p.2.s) R)

set_option maxHeartbeats 850000 in
theorem full_scheduled_post [PeriodBounds.FlagTests.Optics] [ArrayRecovery]
    [DiskErrorBound.{0,1}] [StateCosts] [Vec.Meter] [Vec.Density]
    {f : Ultrafilter ℕ} (hu : (f : Filter ℕ) ≤ atTop)
    (ii : Complex.I ∈ W.E) (fits : ∀ᶠ N in atTop, X.Fits N)
    (t : ∀ᶠ N in atTop, PostBoundaryTest L X N f) :
    ∀ᶠ N in atTop, FullAt f False PP.floor (fun _ : Unit => X) N := by
  have hp : ∀ᶠ N : ℕ in atTop, ∀ j, ((charts L) j).Plays N :=
    eventually_all.mpr (fun j => (L j).plays)
  filter_upwards [hp,eventually_ge_atTop 1,fits,t] with N plays hn hf test
  intro Z _ _ α lo hi win τ _ v hv
  obtain ⟨U,hU,r,run⟩ := test Z win v hv
  refine ⟨U,hU,r,?_⟩
  intro S k b sch
  have env := environment (blocks L) (family L) ii hv win hu sch hU (fun j => (L j).shown U)
    (Eventually.of_forall fun i => sounds L (b i)) (charts L) hn plays
  obtain ⟨G,C,B,hc,raw,m,A,sc,eq,pre⟩ := run sch env
  let D := ChartGrid.devices (charts L) G hi
  have edges : Edged k Therm.front α (Device.seen D) :=
    ChartGrid.from_post (Ultrafilter.of_le _) sch.scale.tr (charts L)
      plays G raw
  let M := Finset.univ.sup (fun i => (X.wt i).natAbs)
  have wt : InScale M X.wt := by
    intro i
    have e : (X.wt i).natAbs ≤ M := Finset.le_sup
      (f := fun j => (X.wt j).natAbs) (Finset.mem_univ i)
    omega
  have cl : MarkedOrbitBranch.Clusters S.U b := by
    rw [sch.ultra]
    exact fun s h => Filter.Eventually.filter_mono hu (sch.cluster s h)
  have code : Device.Computable D (fun _ p => X.score S b p) lo C :=
    ChartGrid.compute_of_boundaries (charts L) G sch.scale.tr
    (fun _ p => X.score S b p) m A sc eq
    (fun w => reference_fit X hf cl w.dev.pick) (fun _ => wt) pre
  intro B' _ q hq
  exact Device.compare_output D (fun _ p => X.score S b p) sch.scale.tr win hc (framed_of_edged edges) code q hq

end AbsoluteHodge.Bridge.Disk.LineSource
