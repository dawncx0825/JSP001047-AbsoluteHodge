module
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
variable {L : ℕ} {C : ℝ}
def EarPaths (L : ℕ) (C δ : ℝ) (k : LogScale S.U) (big : ∀ i, 2 ≤ k.height i)
    (q : ArithmeticGates T (windings plan)) (W : Bool → ℝ) (η J τ : ℝ)
    {F : PacketField (a i).leaf} (r : q.Receipt F.φ M X)
    {P : ExactCosts.Prices F.K} (book : Book P U) (pick : ∀ j, Pick (a i).leaf j)
    (x : EvaluationWindow a) : Prop :=
  let c : PacketChoices (a i).leaf U := ⟨F,P,book,pick⟩
  let j := x.packet i
  let ℓ := r.branchAt W
  let g := evaluate q F.φ (k.height i) η
  ∀ wick : Wick (k.height i) U,
    let b := site c j wick (big i)
    letI : Fact (FlagTests.FlagTemplateLaws b.fuel.C) := ⟨c.book.fuel_league wick (c.σ j)⟩
    ∀ (_ : b.fuel.Policy) (change : x.arch i = b.fuel.A),
    let song := moved (a := a) (i := i) change (x.sings t k.height f.C i)
    ∀ hd : ModeEstimates.Depth T W, ∃ angle : Spin → ℝ, ∀ z (θ : Spin),
      letI : AddCommGroup (windings plan z).X := inferInstanceAs (AddCommGroup (plan.M V.RankI z))
      letI : AddCommGroup (windings plan z).Y := inferInstanceAs (AddCommGroup (plan.M V.RankI z))
      PathsAt Therm.front L C (tolerance (panelAmp V.RankI f.N J Therm.front.width) (τ^2/33)) δ J
        ((q.loopData z).gong b.fuel η (pick j) (rim (W true) (θ true))
          (fun _ => (hd.annulusPair T.eye q.e).phase (θ false)))
        b.fuel.ink ((slotStudy ℓ (c.σ j) g b.fuel.ink (fun w => song (swirl (ℓ.S true) w) (angle w))
          J Therm.front.width z).seed θ)
        (b.fuel.ink.G.bilevel (windings plan z).rack.partition J (J+Therm.front.width))

variable {E : ArchCharts V} {ε : ℝ} {x y : Choices a U → EvaluationWindow a}
def LocalPaths (L : ℕ) (C δ : ℝ) (k : LogScale S.U) (big : ∀ i, 2 ≤ k.height i)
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
    EarPaths L C δ (S := S) k big q (depths f.C (k.height i) d.β) η J τ (F := F) r book pick z

def PathEstimates (k : LogScale S.U) (big : ∀ i, 2 ≤ k.height i)
    (a : ℕ → Hour V I) (U : Ultrafilter ℕ) (E : ArchCharts V) (α : ℝ) (T : Tent V) : Prop :=
  ∀ f : HodgeBounds.Format, f.Valid α →
  ∀ᶠ M in atTop, ∃ᶠ J : ℝ in atTop, ∃ (L : ℕ) (C : ℝ), ∀ τ : ℝ, 0 < τ → ∀ δ : ℝ, 0 < δ →
  ∃ᶠ η in 𝓝[>] (0:ℝ), ∀ (m : Choices a U) (z : EvaluationWindow a),
    seesEar (k := k) big Therm.front E m z →
    ∀ᶠ i in S.U, LocalPaths L C δ (S := S) k big T f α M J τ η i m z

theorem peaks_of_paths (paths : PathEstimates (S:=S) k big a U E α T) :
    PeakEstimates (S:=S) k big a U E α T := by
  intro f valid
  filter_upwards [paths f valid] with M orders
  refine (orders.and_eventually (eventually_ge_atTop 0)).mono ?_
  intro J hJ τ ht
  obtain ⟨⟨L,C,witness⟩,hj⟩ := hJ
  let R := max (panelWidth V.RankI f.N) J
  have he : 0 < (tolerance (panelAmp V.RankI f.N J Therm.front.width) (τ^2/33)) := tolerance_pos (by positivity)
  obtain ⟨rate,lim,ready⟩ := actual_balance Therm.front L C R
  obtain ⟨δ,hδ,cal⟩ := ready ((tolerance (panelAmp V.RankI f.N J Therm.front.width) (τ^2/33))/5) (by positivity)
  have price : 0 < (ModeEstimates.fee T (cap f) M : ℝ) := by
    exact_mod_cast ModeEstimates.fee_pos T (cap f) M
  have small : ∀ᶠ η in 𝓝[>] (0:ℝ), η < min δ (δ / ModeEstimates.fee T (cap f) M) :=
    mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (lt_min hδ (div_pos hδ price)))
  refine ((witness τ ht δ hδ).and_eventually (small.and (fee_small (f:=f) (J:=J) T M ht))).mono ?_
  intro η H m z obs
  have ep := H.2.2.1
  have fee := ((lt_div_iff₀' price).mp (lt_min_iff.mp H.2.1).2).le
  have dec := lim.eventually (gt_mem_nhds (mul_pos hδ ep))
  filter_upwards [H.1 m z obs,k.grows cal,k.grows dec,
    depth_fit (T:=T) big valid ep H.2.2.2.1] with i high use low fit
  intro act serve d fits plan ok q eq est F r P book pick hm wick b pol change
  obtain ⟨hf,pool⟩ := fit d.β fits.β
  obtain ⟨angle,walk⟩ := high act serve d fits plan ok q eq est F r P book pick hm wick pol change pool.toDepth
  refine ⟨angle,fun l => ?_⟩
  let c : PacketChoices (a i).leaf U := ⟨F,P,book,pick⟩
  let j := z.packet i
  let : Fact (FlagTests.FlagTemplateLaws b.fuel.C) := ⟨c.book.fuel_league wick (c.σ j)⟩
  let : b.fuel.MatchedTemperature := c.book.fuel_melted wick (c.σ j)
  have hk := one_lt_two.trans_le (big i)
  have bal : Balance b.fuel Therm.front L C R (tolerance (panelAmp V.RankI f.N J Therm.front.width) (τ^2/33) / 5) δ η := use b.fuel rfl η ep (lt_min_iff.mp H.2.1).1.le low.le
  have width_ok := (panel_width (ι:=V.RankI) hk ok.plan l).trans
    (mul_le_mul_of_nonneg_right (le_max_left _ J) (Real.log_pos hk).le)
  exact slot_paths (z:=l) (c:=b) r
    (fun θ => moved (a:=a) (i:=i) change (z.sings t k.height f.C i)
      (swirl ((r.branchAt (depths f.C (k.height i) d.β)).S true) θ) (angle θ))
    (act.tuned j (pick j)) pool.toDepth pool.s (pool.w.trans (T.c_lt.trans T.c'_rw))
    T.eye hf fee bal he hk hj (add_nonneg hj Therm.front.width_nonneg) (le_max_right _ _) width_ok (walk l)

#print axioms peaks_of_paths
end AbsoluteHodge.Bridge.K1
