module
public import Bridge.K1CommonCost
import OAI.NumberTheory.Transcendence.PeriodBounds.Crossing.CyclicCrossingProofs

@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.K1.FixedCost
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

variable {E : ArchCharts V} {x y : Choices a U → EvaluationWindow a}

open ShearCalibration

/- These four filters restrict the earlier all-survey argument to one
common bound. This is enough for the devices chosen by common_speed. -/
variable {capCost : ℝ}
def EarEstimates (capCost : ℝ) (k : LogScale S.U) (big : ∀ i, 2 ≤ k.height i)
    (a : ℕ → Hour V I) (U : Ultrafilter ℕ) (E : ArchCharts V) (α : ℝ) (T : Tent V) : Prop :=
  ∀ f : HodgeBounds.Format, f.Valid α →
  ∀ᶠ M in atTop, ∃ᶠ J : ℝ in atTop, ∀ τ : ℝ, 0 < τ →
  ∃ᶠ η in 𝓝[>] (0:ℝ), ∀ (m : Choices a U) (z : EvaluationWindow a),
    seesEar (k := k) big Therm.front E m z ∧ Priced k E capCost z →
    ∀ᶠ i in S.U, LocalTurns (S := S) k big T f α M J τ η i m z

def PeakEstimates (capCost : ℝ) (k : LogScale S.U) (big : ∀ i, 2 ≤ k.height i)
    (a : ℕ → Hour V I) (U : Ultrafilter ℕ) (E : ArchCharts V) (α : ℝ) (T : Tent V) : Prop :=
  ∀ f : HodgeBounds.Format, f.Valid α →
  ∀ᶠ M in atTop, ∃ᶠ J : ℝ in atTop, ∀ τ : ℝ, 0 < τ →
  ∃ᶠ η in 𝓝[>] (0:ℝ), ∀ (m : Choices a U) (z : EvaluationWindow a),
    seesEar (k := k) big Therm.front E m z ∧ Priced k E capCost z →
    ∀ᶠ i in S.U, LocalPeaks (S := S) k big T f α M J τ η i m z

def PathEstimates (capCost : ℝ) (k : LogScale S.U) (big : ∀ i, 2 ≤ k.height i)
    (a : ℕ → Hour V I) (U : Ultrafilter ℕ) (E : ArchCharts V) (α : ℝ) (T : Tent V) : Prop :=
  ∀ f : HodgeBounds.Format, f.Valid α →
  ∀ᶠ M in atTop, ∃ᶠ J : ℝ in atTop, ∃ (L : ℕ) (C : ℝ), ∀ τ : ℝ, 0 < τ → ∀ δ : ℝ, 0 < δ →
  ∃ᶠ η in 𝓝[>] (0:ℝ), ∀ (m : Choices a U) (z : EvaluationWindow a),
    seesEar (k := k) big Therm.front E m z ∧ Priced k E capCost z →
    ∀ᶠ i in S.U, LocalPaths L C δ (S := S) k big T f α M J τ η i m z

def BettiEstimates (capCost : ℝ) (k : LogScale S.U) (big : ∀ i, 2 ≤ k.height i)
    (a : ℕ → Hour V I) (U : Ultrafilter ℕ) (E : ArchCharts V) (α : ℝ) (T : Tent V) : Prop :=
  ∀ f : HodgeBounds.Format, f.Valid α →
  ∀ᶠ M in atTop, ∃ᶠ J : ℝ in atTop, ∃ (L : ℕ) (C : ℝ), ∀ τ : ℝ, 0 < τ → ∀ δ : ℝ, 0 < δ →
  ∃ᶠ η in 𝓝[>] (0:ℝ), ∀ (m : Choices a U) (z : EvaluationWindow a),
    seesEar (k := k) big Therm.front E m z ∧ Priced k E capCost z →
    ∀ᶠ i in S.U, LocalBetti L C δ (S := S) k big T f α M J τ η i m z

theorem betti_priced {N : ℕ} (plays : ∀ j, (E j).Plays N)
    (norm : T.normalize = true) (lo : 1 ≤ T.C) (hD : 0 ≤ capCost)
    :
    BettiEstimates capCost (S:=S) k big a U E α T := by
  intro f valid
  obtain ⟨C,⟨bound,hit⟩,hi,nodes⟩ :=
    ((all_last_costs plays T hD).and ((eventually_ge_atTop (T.C:ℝ)).and
      (node_edges_large T valid.pos))).exists
  apply Eventually.of_forall
  intro M
  refine (eventually_ge_atTop (0:ℝ)).frequently.mono ?_
  intro J hj
  refine ⟨routeCeiling T,C,?_⟩
  intro τ ht δ hδ
  have pos : 0 < tolerance (panelAmp V.RankI f.N J Therm.front.width) (τ^2/33) / 5 :=
    div_pos (tolerance_pos (by positivity)) (by norm_num)
  have near : ∀ᶠ η in 𝓝[>] (0:ℝ), 0 < η := self_mem_nhdsWithin
  apply near.frequently.mono
  intro η ep m x hx
  filter_upwards [k.grows nodes,hx.2 _ (mul_pos hδ ep) _ pos J hj] with i geo bands
  intro active serve d fits plan ok q he est F r P book pick hm wick b pol change z u _ hw cast _
  let j := x.packet i
  let : Fact (FlagTests.FlagTemplateLaws b.fuel.C) := ⟨book.fuel_league wick (F.sel (pick j))⟩
  have tuned := active.tuned j (x.pick i)
  have house : House T (a i) := ⟨serve.stage,fun h => by simp [norm] at h⟩
  have hear := serve.acct.hears he ((lineup serve.two ok.plan).band z) tuned
  obtain ⟨d₀,budget,close⟩ := transport_band change bands z.1 (plan.bin z).r
  let marks : ∀ j, b.fuel.A ((windings plan z).Tag j) := fun _ => d₀
  have price : EligibleBand (windings plan z) b.fuel E (change ▸ x.motifs i) marks capCost (δ*η) :=
    fun _ => budget
  exact betti_coordinates hear house tuned norm (est.valid z) lo hi price bound
    (fun c => hit c serve.stage.toAdmissibleStage) hj (close b.fuel.ink.G) (route_le T z.1)
    (geo u serve.stage.toAdmissibleStage tuned hw _)

theorem paths_of_seats (test : BettiEstimates capCost (S:=S) k big a U E α T) :
    PathEstimates capCost (S:=S) k big a U E α T := by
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
  exact ear_paths_of_betti r (at_site obs.1 hm).1 act serve ok.plan eq est.valid
    (fit d.β fits.β).2.s rfl
    (high act serve d fits plan ok q eq est F r P book pick hm)

theorem peaks_of_paths (paths : PathEstimates capCost (S:=S) k big a U E α T) :
    PeakEstimates capCost (S:=S) k big a U E α T := by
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

theorem ears_of_peaks (mesh : MeshPrinciple)
    (peaks : PeakEstimates capCost (S:=S) k big a U E α T) :
    EarEstimates capCost (S:=S) k big a U E α T := by
  intro f valid
  filter_upwards [peaks f valid] with M orders
  refine (orders.and_eventually (eventually_ge_atTop 0)).mono ?_
  intro J hJ τ ht
  have pos : 0 < τ^2 / 33 := by positivity
  have cost := mean_eventually T valid.pos pos (cap f) M J Therm.front.width
    (panelAmp V.RankI f.N J Therm.front.width)
  refine ((hJ.1 τ ht).and_eventually (cost.and (fee_small (f:=f) (J:=J) T M ht))).mono ?_
  intro η rate m z obs
  filter_upwards [rate.1 m z obs,k.grows rate.2.1,
    depth_fit (T:=T) big valid rate.2.2.1 rate.2.2.2.1] with i high budget fit
  intro act serve d fits plan ready q he est F r P book pick hm wick b pol change
  obtain ⟨angle,peak⟩ := high act serve d fits plan ready q he est F r P book pick hm wick pol change
  refine ⟨angle,fun l => ⟨peak l,?_⟩⟩
  let c : PacketChoices (a i).leaf U := ⟨F,P,book,pick⟩
  let j := z.packet i
  letI : Fact (FlagTests.FlagTemplateLaws b.fuel.C) := ⟨c.book.fuel_league wick (c.σ j)⟩
  have hp := act.tuned j (pick j)
  obtain ⟨hf,pool⟩ := fit d.β fits.β
  have hz := pool.w.trans (T.c_lt.trans T.c'_rw)
  obtain ⟨ρ,_,rev⟩ := reverb_gate (D:=cap f) q (big i) hf.pos serve.acct serve.norm
    ready.plan he (fun j => (est.valid j).ready) hp pool.s hz b r 1 zero_lt_one
  exact mesh_slot (z:=l) (c:=b) r (fun θ => moved (a:=a) (i:=i) change (z.sings t k.height f.C i) (swirl ((r.branchAt (depths f.C (k.height i) d.β)).S true) θ) (angle θ)) mesh hp (act.acts j (pick j)) hJ.2 Therm.front.width_nonneg
    pool.toDepth hf ready.plan pool.s budget.1 T.eye (budget.2 l.1) rev

theorem measured_ears (chosen : Digit.val = 2 ∨ Digit.val = 5)
    (hx : ∀ m, seesEar (k := k) big t E m (x m)) (hy : ∀ m, seesEar (k := k) big t E m (y m))
    (px : ∀ m, Priced k E capCost (x m)) (py : ∀ m, Priced k E capCost (y m))
    (active : ∀ᶠ i in S.U, Engagement T (a i))
    (schedule : ∀ D, ∀ᶠ M in atTop, ∀ᶠ i in S.U,
      Service T (a i) (k.height i) D M (allowance k a α i) ∅)
    (run : EarEstimates capCost (S := S) k big a U E α T) :
    Post.Measured k t (pairViews x y) α := by
  let := stave
  let := OperatorBounds.holds
  intro f valid H hH
  obtain ⟨M,service,orders⟩ := ((schedule (seatCount V f.N)).and (run f valid)).exists
  refine Eventually.of_forall fun n δ hδ =>
    (orders.and_eventually (eventually_ge_atTop 0)).mono ?_
  rintro J ⟨hJ,pos⟩
  refine ⟨panelAmp V.RankI f.N J Therm.front.width,?_⟩
  intro v s room w τ ht
  obtain ⟨ε,ep,small⟩ := arc_tolerance (V := V) (f := f) (J := J) ht
  obtain ⟨η,turn,hη,one,fee⟩ :=
    ((hJ τ ht).and_eventually (fee_small (f := f) (J := J) T M ht)).exists
  let Q : Post.Scope S.U (Choices a U) := {
    good := fun i m => ∀ z, pairViews x y m z →
      LocalTurns (S := S) k big T f α M J τ η i m z
    often := fun m => by
      filter_upwards [turn m (x m) ⟨hx m,px m⟩,turn m (y m) ⟨hy m,py m⟩] with i l r
      rintro z (rfl|rfl)
      · exact l
      · exact r }
  let B := ModeEstimates.fee T (cap f) M
  apply Eventually.frequently
  filter_upwards [eventually_ge_atTop B,eventually_room V.RankI f.N J Therm.front.width]
    with N hn shot
  refine ⟨B,Q.both (clearedPair chosen hx hy w.hT T valid ep),
    by exact_mod_cast ModeEstimates.fee_pos T (cap f) M,?_⟩
  filter_upwards [active,service,depth_fit (T := T) big valid hη one] with i act serve fit
  intro d fits plan ready p
  let W := depths f.C (k.height i) d.β
  obtain ⟨hf,pool⟩ := fit d.β fits.β
  obtain ⟨q,he,est⟩ := serve.exact_root (windings plan) (lineup serve.two ready.plan)
  obtain ⟨field,offers⟩ := Stave.letters est serve.pos serve.low
  refine ⟨field,?_⟩
  intro F hF
  obtain ⟨r,_⟩ := offers F.φ hF
  refine ⟨r.branchAt W,rowModes (k.height i) η,evaluate q F.φ (k.height i) η,
    rfl,pool.toDepth.pos,crew_gate _ _ (big i),prices_gate r hf (pool.toDepth.pos true) hn ?_,?_⟩
  · change (B:ℝ) * (allowance k a α i / (k.height i) ^ d.β) ≤ _
    rw [allowance,mul_div_assoc',mul_comm ((k.height i) ^ α),← mul_assoc]
  · intro P book pick
    exact ear_primitive (Q := Q) (F := F) (d := d) (plan := plan) chosen hx hy valid ep pos ht
      small shot act serve ready.plan fits he (fun j => (est.valid j).ready) hf pool.toDepth
      pool.s (pool.w.trans (T.c_lt.trans T.c'_rw)) rfl hn fee r book pick w
      (fun m hm good z hz => good z hz act serve d fits plan ready q he est F r P book pick hm)

#print axioms measured_ears
#print axioms betti_priced
end AbsoluteHodge.Bridge.K1.FixedCost
