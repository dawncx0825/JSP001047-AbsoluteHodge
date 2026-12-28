module
import Bridge.K1Inputs
public import Bridge.K1BettiSeats
public import Bridge.K1SlotPaths
public import Bridge.K1EarTarget
public import Bridge.K1MeshSlot
import OAI.NumberTheory.Transcendence.PeriodBounds.Crossing.CyclicCrossingProofs

@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.K1
open OAI.NumberTheory.Transcendence PeriodBounds HodgeBounds FourierGates Filter Topology
open Schanuel.Circuit Schanuel.ShiftedLattice Schanuel.Presentation Schanuel.MovingFlags VolumeComparison PriceSelection
open HodgeBounds.DiagramBounds Seating Arena SeedCompilation PP LimitStates
open OAI.Analysis.Harmonic MeasureTheory
open Puiseux MarkedSystems
open scoped Alphabet

attribute [local instance] OriginalSpaceLaws.holds FullBand.Core.holds Arena.Facts.holds
  StateSpace.CoreLaw.holds FieldComparison.CentroidCosts.holds GlobalRecentering.holds
variable [Digit] {I : Type} {U : Ultrafilter ℕ} {V : Chapel} {a : ℕ → Hour V I}
    {S : Scale ℕ} {k : LogScale S.U} {N n R : ℕ} {f : HodgeBounds.Format}
    {i : ℕ} {d : Desc a i} {p : Probe d.Y}
    {plan : Plan (a i).SectorChart f.N} {v : Invoice V.RankI f.N}
    {s : SeedCompilation.Stage} {room : SeedCompilation.Room}
    {α H δ B τ A J hi : ℝ}
    {big : ∀ i, 2 ≤ k.height i}

local notation "hgt" => k.height i
local notation "t" => Therm.front

open CompositeHeights

variable {T : Tent V} {Q : Post.Scope S.U (Choices a U)}
    {q : ArithmeticGates T (windings plan)} {η : ℝ} {W : Bool → ℝ}
    {M D : ℕ} {X : ℝ}

set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 220000

open ShearCalibration
variable {E : ArchCharts V} {ε : ℝ} {x y : Choices a U → EvaluationWindow a}
def LocalBetti (L : ℕ) (C δ : ℝ) (k : LogScale S.U) (big : ∀ i, 2 ≤ k.height i)
    (T : Tent V) (f : HodgeBounds.Format) (α : ℝ) (M : ℕ) (J τ η : ℝ)
    (i : ℕ) (m : Choices a U) (z : EvaluationWindow a) : Prop :=
  Engagement T (a i) →
  Service T (a i) (k.height i) (seatCount V f.N) M (allowance k a α i) ∅ →
  ∀ d : Desc a i, d.Fits f (k.height i) →
  ∀ plan : Plan (a i).SectorChart f.N, Ready (k.height i) d.plate plan →
  ∀ q : ArithmeticGates T (windings plan), q.e = bandRoot V (k.height i) (seatCount V f.N) →
  q.HodgeEstimate (windEncore T I) (k.height i) (seatCount V f.N) M (allowance k a α i) ∅ →
  ∀ (F : PacketField (a i).leaf) (_r : q.Receipt F.φ M (allowance k a α i))
    (P : ExactCosts.Prices F.K) (book : Book P U) (pick : ∀ j, Pick (a i).leaf j),
    m i = (⟨F,P,book,pick⟩ : PacketChoices (a i).leaf U) →
    BettiSeats L C δ (S := S) k big q (depths f.C (k.height i) d.β) η J τ F book pick z

def BettiEstimates (k : LogScale S.U) (big : ∀ i, 2 ≤ k.height i)
    (a : ℕ → Hour V I) (U : Ultrafilter ℕ) (E : ArchCharts V) (α : ℝ) (T : Tent V) : Prop :=
  ∀ f : HodgeBounds.Format, f.Valid α →
  ∀ᶠ M in atTop, ∃ᶠ J : ℝ in atTop, ∃ (L : ℕ) (C : ℝ), ∀ τ : ℝ, 0 < τ → ∀ δ : ℝ, 0 < δ →
  ∃ᶠ η in 𝓝[>] (0:ℝ), ∀ (m : Choices a U) (z : EvaluationWindow a),
    seesEar (k := k) big Therm.front E m z →
    ∀ᶠ i in S.U, LocalBetti L C δ (S := S) k big T f α M J τ η i m z

theorem paths_of_seats (test : BettiEstimates (S:=S) k big a U E α T) :
    PathEstimates (S:=S) k big a U E α T := by
  intro f valid
  filter_upwards [test f valid] with M orders
  apply orders.mono
  rintro J ⟨L,C,checks⟩
  refine ⟨L,C,?_⟩
  intro τ ht δ hδ
  apply (checks τ ht δ hδ).mono
  intro η rate m z obs
  filter_upwards [rate m z obs,depth_fit (T:=T) big valid zero_lt_one le_rfl] with i high fit
  intro act serve d fits plan ok q eq est F r P book pick hm
  exact ear_paths_of_betti r (at_site obs hm).1 act serve ok.plan eq est.valid
    (fit d.β fits.β).2.s rfl
    (high act serve d fits plan ok q eq est F r P book pick hm)

#print axioms paths_of_seats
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

def OneEarBetti : Prop :=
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
    BettiEstimates (S := S) k env.big a u₀ (charts L) α T

theorem paths_of_one_ear_betti (paths : OneEarBetti) : OneEarPaths := by
  intro W s Z _ _ two α lo hi win τ _ v gen
  obtain ⟨U,hU,r,run⟩ := paths s Z two win v gen
  refine ⟨U,hU,r,?_⟩
  intro S k b sch
  dsimp only
  intro N env T minted norm engaged
  exact paths_of_seats (run sch env T minted norm engaged)

theorem arithmetic_of_betti (paths : OneEarBetti) : TwoPacketArithmetic :=
  arithmetic_of_paths (paths_of_one_ear_betti paths)

theorem absolute_of_betti (geo : CuspSpreading) (paths : OneEarBetti) : JSP001047 :=
  absolute_of_paths geo (paths_of_one_ear_betti paths)

#print axioms paths_of_one_ear_betti
#print axioms arithmetic_of_betti
#print axioms absolute_of_betti
#check absolute_of_betti
end AbsoluteHodge.Bridge.RankTest
