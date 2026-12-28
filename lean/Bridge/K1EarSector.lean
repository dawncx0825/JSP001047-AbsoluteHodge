module
public import Bridge.K1EarScope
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

/-- The packet label and the complex extension used by the window are fixed.
Only two pointwise estimates remain for a common choice of angle. -/
def EarTurns (k : LogScale S.U) (big : ∀ i, 2 ≤ k.height i)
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
    ∃ angle : Spin → ℝ, ∀ z, Turns
        (slotStudy ℓ (c.σ j) g b.fuel.ink (fun θ => song (swirl (ℓ.S true) θ) (angle θ))
          J Therm.front.width z) (panelAmp V.RankI f.N J Therm.front.width) (τ^2/33)

variable {E : ArchCharts V} {ε : ℝ} {x y : Choices a U → EvaluationWindow a}

theorem ear_primitive (chosen : Digit.val = 2 ∨ Digit.val = 5)
    (hx : ∀ m, seesEar (k := k) big t E m (x m)) (hy : ∀ m, seesEar (k := k) big t E m (y m))
    (valid : f.Valid α) (ep : 0 < ε)
    (hJ : 0 ≤ J) (hτ : 0 < τ)
    (small : Therm.front.width * (2 * J + Therm.front.width) * ε < tol ^ 2)
    (shot : RoomForShot V.RankI f.N J Therm.front.width N)
    (active : Engagement T (a i))
    (serve : Service T (a i) hgt (seatCount V f.N) M X ∅)
    (fit : plan.Fits hgt) (fits : d.Fits f hgt)
    (he : q.e = bandRoot V hgt (seatCount V f.N))
    (ready : ∀ j, (windings plan j).Ready (q.loopData j).kits T.normalize)
    (hf : ModeEstimates.Fit hgt η W D) (hd : ModeEstimates.Depth T W)
    (hs : Real.exp (-W true) < T.rs) (hz : Real.exp (-W false) < T.rw)
    (ws : W true = hgt ^ d.β)
    (hn : ModeEstimates.fee T D M ≤ N) (fee : ModeEstimates.fee T D M * η ≤ tol)
    {F : PacketField (a i).leaf} {P : ExactCosts.Prices F.K}
    (r : q.Receipt F.φ M X) (book : Book P U) (pick : ∀ j, Pick (a i).leaf j)
    (w : Issued v Therm.front.width J amp δ s room)
    (turn : ∀ m : Choices a U, m i = (⟨F,P,book,pick⟩ : PacketChoices (a i).leaf U) →
      Q.good i m → ∀ z, pairViews x y m z →
      EarTurns (S := S) k big q W η J τ (F := F) r book pick z) :
    Primitive (plan := plan) (k := k) (d := d) (F := F) w (r.branchAt W)
      (rowModes hgt η) (evaluate q F.φ hgt η) book pick N n p τ H
      ((Q.both (clearedPair chosen hx hy w.hT T valid ep)).within (pairViews x y) i) := by
  rintro m hm z ⟨pair,good,ok⟩ Y disk
  have ear : seesEar (k := k) big t E m z := by
    rcases pair with rfl|rfl
    · exact hx m
    · exact hy m
  obtain ⟨pay,clear⟩ := ok z pair
  obtain ⟨_,wick,pol,change⟩ := at_site ear hm
  let c : PacketChoices (a i).leaf U := ⟨F,P,book,pick⟩
  let j := z.packet i
  let b := site c j wick (big i)
  let : b.fuel.Policy := pol
  let : Fact (FlagTests.FlagTemplateLaws b.fuel.C) := ⟨c.book.fuel_league wick (c.σ j)⟩
  let orig := z.sings t k.height f.C i
  let ℓ := r.branchAt W
  let g := evaluate q F.φ hgt η
  let song := moved (a := a) (i := i) change orig
  obtain ⟨Z,center,hdisk⟩ := moved_disk (d := d) change n p orig Y disk
  obtain ⟨angle,angles⟩ := turn m hm good z pair wick pol change
  have hp := active.tuned j (pick j)
  refine ⟨j,wick,big i,pol,inferInstance,b.fuel.ink,song,angle,Z,q.Basic F.φ hgt η,
    center,basic_gate q F.φ hgt η,
    reverb_gate q (big i) hf.pos serve.acct serve.norm fit he ready hp hs hz b r,
    sturdy_gate r hf hd hs hz hp hn,?_,?_,?_⟩
  · intro θ
    exact moved_clear (d := d) change orig (clear d fits _ _)
  · intro l
    have run : CastControl (slotStudy ℓ (c.σ j) g b.fuel.ink
        (fun θ => song (swirl (ℓ.S true) θ) (angle θ)) J Therm.front.width l) amp (τ^2/33) := by
      refine casts_of_turns ?_ ?_ (angles l)
      · intro θ
        have sw : ‖swirl (ℓ.S true) θ‖ < T.rs := by rw [norm_swirl]; exact hs
        exact slot_radial (u := swirl (ℓ.S true)) (angle := angle) (θ := θ)
          ℓ (c.σ j) g b.fuel.ink change hJ (tolerance_pos (by positivity)) small
          (pay serve.stage.toAdmissibleStage active plan fit _ sw (angle θ) l)
      · filter_upwards [cheap_gate r hf hd hs hz hp fee] with n h θ
        exact near_slot (h.mono fun i hi => hi l)
    exact sector_of_casts hJ Therm.front.width_nonneg (by positivity) fit shot
      (crew_gate hgt η (big i)) (basic_gate q F.φ hgt η)
      (reverb_gate q (big i) hf.pos serve.acct serve.norm fit he ready hp hs hz b r)
      run.1 run.2
  · change SpecAt _ _ (W true) _ _ _ _
    rw [ws]
    exact hdisk

#print axioms ear_primitive
end AbsoluteHodge.Bridge.K1
