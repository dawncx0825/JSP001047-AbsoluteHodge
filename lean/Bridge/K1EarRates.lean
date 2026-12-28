module
public import Bridge.K1EarSector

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
local notation "amp" => panelAmp V.RankI f.N J Therm.front.width
local notation "tol" => tolerance (panelAmp V.RankI f.N J Therm.front.width) (τ^2/33)

/-- The two logarithmic radii in the observation are already prescribed
by the diagram exponent and the format. -/
def depths (C h β : ℝ) : Bool → ℝ
  | true => h ^ β
  | false => C * h

def cap (f : HodgeBounds.Format) : ℕ := ⌈f.C⌉₊ + 1

lemma depth_fit (big : ∀ i, 2 ≤ k.height i) (valid : f.Valid α)
    (ep : 0 < η) (one : η ≤ 1) :
    ∀ᶠ i in S.U, ∀ β ∈ Set.Icc f.βlo f.βhi,
      ModeEstimates.Fit (k.height i) η (depths f.C (k.height i) β) (cap f) ∧
      ModeEstimates.Pool T (depths f.C (k.height i) β) := by
  filter_upwards [pool_cut k T valid,k.grows (inner_eventually valid.hi valid.pos)]
    with i start bound β hb
  have ord := bound β hb.2
  have high : f.C ≤ (cap f : ℝ) :=
    (Nat.le_ceil _).trans (Nat.cast_le.mpr (Nat.le_succ _))
  refine ⟨⟨big i,ep,one,ord,Nat.succ_pos _,mul_le_mul_of_nonneg_right high
    (zero_le_two.trans (big i))⟩,ModeEstimates.Pool.of_ge ?_⟩
  intro z
  cases z
  · exact (start β hb).trans ord
  · exact start β hb

lemma fee_small (T : Tent V) (M : ℕ) (pos : 0 < τ) :
    ∀ᶠ η in 𝓝[>] (0 : ℝ), 0 < η ∧ η ≤ 1 ∧
      ModeEstimates.fee T (cap f) M * η ≤ tol := by
  have h : 0 < tol := tolerance_pos (by positivity)
  have hfee : 0 < (ModeEstimates.fee T (cap f) M : ℝ) := by
    exact_mod_cast ModeEstimates.fee_pos T (cap f) M
  have tiny : ∀ᶠ η in 𝓝[>] (0:ℝ), η < min 1 (tol / ModeEstimates.fee T (cap f) M) :=
    mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (lt_min zero_lt_one (div_pos h hfee)))
  filter_upwards [self_mem_nhdsWithin,tiny] with η lower upper
  exact ⟨lower,(lt_min_iff.mp upper).1.le,(le_div_iff₀' hfee).mp (lt_min_iff.mp upper).2.le⟩

/-- The remaining estimates are local to a single survey at a time.
All covering fields, gates and prices are allowed to vary. -/
def LocalTurns (k : LogScale S.U) (big : ∀ i, 2 ≤ k.height i)
    (T : Tent V) (f : HodgeBounds.Format) (α : ℝ) (M : ℕ) (J τ η : ℝ)
    (i : ℕ) (m : Choices a U) (z : EvaluationWindow a) : Prop :=
  Engagement T (a i) →
  Service T (a i) (k.height i) (seatCount V f.N) M (allowance k a α i) ∅ →
  ∀ d : Desc a i, d.Fits f (k.height i) →
  ∀ plan : Plan (a i).SectorChart f.N, Ready (k.height i) d.plate plan →
  ∀ q : ArithmeticGates T (windings plan), q.e = bandRoot V (k.height i) (seatCount V f.N) →
  q.HodgeEstimate (windEncore T I) (k.height i) (seatCount V f.N) M (allowance k a α i) ∅ →
  ∀ (F : PacketField (a i).leaf) (r : q.Receipt F.φ M (allowance k a α i))
    (P : ExactCosts.Prices F.K) (book : Book P U) (pick : ∀ j, Pick (a i).leaf j),
    m i = (⟨F,P,book,pick⟩ : PacketChoices (a i).leaf U) →
    EarTurns (S := S) k big q (depths f.C (k.height i) d.β) η J τ (F := F) r book pick z

def EarEstimates (k : LogScale S.U) (big : ∀ i, 2 ≤ k.height i)
    (a : ℕ → Hour V I) (U : Ultrafilter ℕ) (E : ArchCharts V) (α : ℝ) (T : Tent V) : Prop :=
  ∀ f : HodgeBounds.Format, f.Valid α →
  ∀ᶠ M in atTop, ∃ᶠ J : ℝ in atTop, ∀ τ : ℝ, 0 < τ →
  ∃ᶠ η in 𝓝[>] (0:ℝ), ∀ (m : Choices a U) (z : EvaluationWindow a),
    seesEar (k := k) big Therm.front E m z →
    ∀ᶠ i in S.U, LocalTurns (S := S) k big T f α M J τ η i m z

#print axioms depth_fit
#print axioms fee_small
end AbsoluteHodge.Bridge.K1
