module
public import Bridge.K1EarMatching
public import Bridge.HodgeSpecialization
import Bridge.K1Inputs

@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.RankTest
open Filter Disk Disk.LineSource OrbitFrame Isolate OAI.NumberTheory.Transcendence.PeriodBounds.ArithmeticOrbits
open OAI.NumberTheory.Transcendence PeriodBounds PeriodBounds.MarkedSystems
open PeriodBounds.HodgeBounds FourierGates PeriodBounds.SchwarzBounds PP K1
open Schanuel.MovingFlags DigitWindows LimitStates FlagInterpolation SurfaceEnergy Device Topology

attribute [local instance] binary FieldComparison.CentroidCosts.holds Arena.Facts.holds
  StateSpace.CoreLaw.holds FullBand.Core.holds ResidueTerms.Claims.holds stock OriginalSpaceLaws.holds
  K1.flag_optics K1.array_recovery

local notation "u₀" => Ultrafilter.of (atTop : Filter ℕ)

/-- One observed survey, with no simultaneous or common prefix condition.
No chart precision occurs in the estimates. -/
def OneEarArithmetic : Prop :=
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
    ∀ T : Tent (chapel (blocks L)), T.g.Minted → T.normalize = true →
    (∀ᶠ i in S.U, Engagement T (a i)) →
    EarEstimates (S := S) k env.big a u₀ (charts L) α T

theorem survey_of_one_ear (h : OneEarArithmetic)
    {W : Hall} (s : LineSource W) (Z : Type) [Fintype Z] [Nonempty Z]
    (two : Fintype.card Z = 2) {α lo hi : ℝ} (win : Window α lo hi) (N : ℕ) :
    SurveyAt (fun _ : Unit => s) Z N α := by
  intro τ _ v hv
  obtain ⟨U,hU,r,run⟩ := h s Z two win v hv
  refine ⟨U,hU,r,?_⟩
  intro S k b sch env D _ c valid
  let : T2Space (chapel (blocks (fun _ : Unit => s))).T := mark_hausdorff W
  exact frame_of_turns (S := S) (Ultrafilter.of_le _) (.inl rfl) env (run sch env) c valid

theorem two_packets_of_one_ear (h : OneEarArithmetic) : TwoPacketArithmetic := by
  intro D s
  constructor
  · apply Eventually.frequently
    apply Eventually.of_forall
    intro N
    have win : Window (3/4) (9/10) (19/20) := by constructor <;> norm_num
    intro τ _ v hv; exact survey_of_one_ear h s Bool (by simp) win N v hv
  · apply Eventually.frequently
    apply Eventually.of_forall
    intro N α lo hi win
    intro τ _ v hv; exact survey_of_one_ear h s (Option (Fin 1)) (by simp) win N v hv

theorem absolute_of_one_ear (geo : CuspSpreading) (h : OneEarArithmetic) :
    JSP001047 := absolute_of_two_packets geo (two_packets_of_one_ear h)

#print axioms two_packets_of_one_ear
#print axioms absolute_of_one_ear
#check absolute_of_one_ear
end AbsoluteHodge.Bridge.RankTest
