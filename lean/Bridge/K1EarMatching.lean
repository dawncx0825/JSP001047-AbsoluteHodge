module
public import Bridge.K1EarRates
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
local notation "amp" => panelAmp V.RankI f.N J Therm.front.width
local notation "tol" => tolerance (panelAmp V.RankI f.N J Therm.front.width) (τ^2/33)

variable {E : ArchCharts V} {x y : Choices a U → EvaluationWindow a}

theorem measured_ears (chosen : Digit.val = 2 ∨ Digit.val = 5)
    (hx : ∀ m, seesEar (k := k) big t E m (x m)) (hy : ∀ m, seesEar (k := k) big t E m (y m))
    (active : ∀ᶠ i in S.U, Engagement T (a i))
    (schedule : ∀ D, ∀ᶠ M in atTop, ∀ᶠ i in S.U,
      Service T (a i) (k.height i) D M (allowance k a α i) ∅)
    (run : EarEstimates (S := S) k big a U E α T) :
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
      filter_upwards [turn m (x m) (hx m),turn m (y m) (hy m)] with i l r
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

theorem frame_of_turns [Finite I] [Nonempty I] [T2Space V.T]
    (free : (U : Filter ℕ) ≤ atTop) (chosen : Digit.val = 2 ∨ Digit.val = 5)
    (env : KEnv k a E N α) (tests : ∀ T : Tent V, T.g.Minted → T.normalize = true →
      (∀ᶠ i in S.U, Engagement T (a i)) → EarEstimates (S := S) k env.big a U E α T) :
    Framed k t α (seesEar (k := k) (U := U) (a := a) env.big t E) := by
  obtain ⟨T,minted,norm,active,run⟩ := height_venue env.spread env.pulse
  apply frame_of_pair_measured free chosen
  intro x y hx hy
  exact measured_ears chosen hx hy active run (tests T minted norm active)

#print axioms measured_ears
#print axioms frame_of_turns
end AbsoluteHodge.Bridge.K1
