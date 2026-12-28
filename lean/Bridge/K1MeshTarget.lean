module
public import Bridge.K1EarPeaks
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

def OneEarPeaks : Prop :=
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
    PeakEstimates (S := S) k env.big a u₀ (charts L) α T

theorem one_ear_of_mesh (mesh : MeshPrinciple) (peaks : OneEarPeaks) :
    OneEarArithmetic := by
  intro W s Z _ _ two α lo hi win τ _ v gen
  obtain ⟨U,hU,r,run⟩ := peaks s Z two win v gen
  refine ⟨U,hU,r,?_⟩
  intro S k b sch
  dsimp only
  intro N env T minted norm engaged
  exact ears_of_peaks mesh (run sch env T minted norm engaged)

theorem two_packets_of_mesh (mesh : MeshPrinciple) (peaks : OneEarPeaks) :
    TwoPacketArithmetic :=
  two_packets_of_one_ear (one_ear_of_mesh mesh peaks)

theorem absolute_of_mesh (geo : CuspSpreading) (mesh : MeshPrinciple) (peaks : OneEarPeaks) :
    JSP001047 := absolute_of_two_packets geo (two_packets_of_mesh mesh peaks)

#print axioms one_ear_of_mesh
#print axioms two_packets_of_mesh
#print axioms absolute_of_mesh
#check absolute_of_mesh
end AbsoluteHodge.Bridge.RankTest
