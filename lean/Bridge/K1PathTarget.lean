module
public import Bridge.K1PathRates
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

def OneEarPaths : Prop :=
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
    PathEstimates (S := S) k env.big a u₀ (charts L) α T

theorem peaks_of_one_ear_paths (paths : OneEarPaths) : OneEarPeaks := by
  intro W s Z _ _ two α lo hi win τ _ v gen
  obtain ⟨U,hU,r,run⟩ := paths s Z two win v gen
  refine ⟨U,hU,r,?_⟩
  intro S k b sch
  dsimp only
  intro N env T minted norm engaged
  exact peaks_of_paths (run sch env T minted norm engaged)

theorem arithmetic_of_paths (paths : OneEarPaths) : TwoPacketArithmetic :=
  Grid.arithmetic_of_peaks (peaks_of_one_ear_paths paths)

theorem absolute_of_paths (geo : CuspSpreading) (paths : OneEarPaths) : JSP001047 :=
  Grid.absolute_of_peaks geo (peaks_of_one_ear_paths paths)

#print axioms peaks_of_one_ear_paths
#print axioms arithmetic_of_paths
#print axioms absolute_of_paths
#check absolute_of_paths
end AbsoluteHodge.Bridge.RankTest
