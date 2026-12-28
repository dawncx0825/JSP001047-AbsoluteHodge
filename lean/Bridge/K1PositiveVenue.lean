module
public import Bridge.K1NodeBounds
import Bridge.K1Inputs
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.K1
open OAI.NumberTheory.Transcendence PeriodBounds HodgeBounds CompositeHeights
open Schanuel.MovingFlags Filter Topology Asymptotics

variable [Digit] {V : Chapel} {I ι : Type} {u : Ultrafilter ι}
    {a : ι → Hour V I} {k : LogScale u} {α : ℝ}
theorem positive_venue [T2Space V.T] [Finite I] [Nonempty I]
    (h : HeightSpread ↑u a) (pace : CoordinateGrowth k a α) :
    ∃ t : Tent V, t.g.Minted ∧ t.normalize = true ∧ 1 ≤ t.C ∧
    (∀ᶠ n in u, Engagement t (a n)) ∧
    ∀ D, ∀ᶠ M in atTop, ∀ᶠ n in u,
      Service t (a n) (k.height n) D M (allowance k a α n) ∅ := by
  obtain ⟨m,adm⟩ := PP.staged_height h
  have ctrl : ControlledChoices a u m true := ⟨by simp,fun _ => h,adm⟩
  have pos : ∀ᶠ x in 𝓝[>] (0:ℝ), 0 < x := self_mem_nhdsWithin
  have limit (x : ℝ) (hx : 0 < x) : ∀ᶠ y in 𝓝[>] (0:ℝ), y < x :=
    mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hx)
  obtain ⟨w,hw,small,run⟩ := (pos.and
    ((limit _ (lt_min m.good zero_lt_one)).and (venue k a m ctrl))).exists
  have w1 : w < 1 := lt_of_lt_of_le small (min_le_right ..)
  have wr : w < m.r := lt_of_lt_of_le small (min_le_left ..)
  have cp : 0 < w / 3 := by positivity
  obtain ⟨g,hg,hc,fit,minted,plays⟩ := height_routes h 0 m adm (w / 3 : ℝ)
    (by exact_mod_cast cp.ne') (by rw [Complex.norm_real,Real.norm_of_nonneg cp.le]; linarith)
  have place : ∀ᶠ n in u, (a n).Anchored m g.O ∧ (a n).Interested g := by
    filter_upwards [adm,plays] with n hn all
    let i := Classical.arbitrary I
    let p := Classical.arbitrary ((a n).Choice i)
    exact ⟨hg.symm ▸ anchored_zero hn,i,p,(all i p).1⟩
  obtain ⟨C,start,hC⟩ := ((run g fit place).and (eventually_ge_atTop 1)).exists
  obtain ⟨s,hs,r,book⟩ := (pos.and ((limit _ g.good).and start)).exists
  let t : Tent V := ⟨m,g,w/3,w/2,w,s,fit,cp,by linarith,by linarith,hc,
    by linarith,wr.le,hs,r.le,C,true⟩
  exact ⟨t,minted,rfl,hC,(plays.and h.straight).mono fun n hn =>
    ⟨fun i p => (hn.1 i p).1,fun i p => (hn.1 i p).2,hn.2⟩,
    fun D => book t rfl rfl rfl rfl rfl rfl D _ ∅ (height_rate h pace)⟩

end AbsoluteHodge.Bridge.K1

namespace AbsoluteHodge.Bridge.RankTest
open Filter Disk Disk.LineSource OrbitFrame Isolate OAI.NumberTheory.Transcendence.PeriodBounds.ArithmeticOrbits
open OAI.NumberTheory.Transcendence PeriodBounds PeriodBounds.MarkedSystems
open PeriodBounds.HodgeBounds FourierGates PeriodBounds.SchwarzBounds PP K1
open Schanuel.MovingFlags DigitWindows LimitStates FlagInterpolation SurfaceEnergy Device Topology

attribute [local instance] binary FieldComparison.CentroidCosts.holds Arena.Facts.holds
  StateSpace.CoreLaw.holds FullBand.Core.holds ResidueTerms.Claims.holds stock OriginalSpaceLaws.holds
  K1.flag_optics K1.array_recovery

local notation "u₀" => Ultrafilter.of (atTop : Filter ℕ)

def PositiveBetti : Prop :=
  ∀ {W : Hall} (s : LineSource W) (Z : Type) [Fintype Z] [Nonempty Z],
    Fintype.card Z = 2 →
    ∀ {α lo hi : ℝ}, Window α lo hi →
    ∀ {τ : Type} [Fintype τ] (v : τ → W.A), Algebra.adjoin W.E (Set.range v) = ⊤ →
    ∃ U ∈ 𝓝 W.zero, ∃ r,
    ∀ {S : Scale ℕ} {k : LogScale S.U} {b : ℕ → MarkedOrbitBranch W Z},
    Scheduled u₀ v α U r S k b →
    let L := fun _ : Unit => s
    let a := packetHours (blocks L) (family L) b
    ∀ {N : ℕ} (env : KEnv k a (charts L) N α),
    ∀ T : Tent (chapel (blocks L)), T.g.Minted → T.normalize = true → 1 ≤ T.C →
    (∀ᶠ i in S.U, Engagement T (a i)) →
    BettiEstimates (S := S) k env.big a u₀ (charts L) α T
theorem survey_positive (h : PositiveBetti)
    {W : Hall} (s : LineSource W) (Z : Type) [Fintype Z] [Nonempty Z]
    (two : Fintype.card Z = 2) {α lo hi : ℝ} (win : Window α lo hi) (N : ℕ) :
    SurveyAt (fun _ : Unit => s) Z N α := by
  intro τ _ v hv
  obtain ⟨U,hU,r,run⟩ := h s Z two win v hv
  refine ⟨U,hU,r,?_⟩
  intro S k b sch env D _ c valid
  let : T2Space (chapel (blocks (fun _ : Unit => s))).T := mark_hausdorff W
  obtain ⟨T,minted,norm,pos,active,service⟩ := positive_venue env.spread env.pulse
  have price := peaks_of_paths (paths_of_seats (run sch env T minted norm pos active))
  have turns := ears_of_peaks (mesh_of_grid Grid.grid_principle) price
  refine frame_of_pair_measured (big:=env.big) (k:=k) (Ultrafilter.of_le _) (.inl rfl) ?_ c valid
  exact fun _ _ hx hy => measured_ears (.inl rfl) hx hy active service turns

theorem packets_positive (h : PositiveBetti) : TwoPacketArithmetic := by
  intro D s
  constructor
  · apply Eventually.frequently
    apply Eventually.of_forall
    intro N
    have win : Window (3/4) (9/10) (19/20) := by constructor <;> norm_num
    intro τ _ v hv; exact survey_positive h s Bool (by simp) win N v hv
  · apply Eventually.frequently
    apply Eventually.of_forall
    intro N α lo hi win τ _ v hv
    exact survey_positive h s (Option (Fin 1)) (by simp) win N v hv

theorem absolute_positive (geo : CuspSpreading) (h : PositiveBetti) :
    JSP001047 := absolute_of_two_packets geo (packets_positive h)

#print axioms packets_positive
#print axioms absolute_positive
#check absolute_positive
end AbsoluteHodge.Bridge.RankTest
