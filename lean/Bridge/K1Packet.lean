module
public import Bridge.K1Sturdy
import OAI.NumberTheory.Transcendence.PeriodBounds.Crossing.CyclicCrossingProofs

/-! The remaining comparison is on the selected physical slots. A
single finite field requirement and a single winding list work for all
books and all embeddings of that packet. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.K1
open OAI.NumberTheory.Transcendence PeriodBounds HodgeBounds FourierGates Filter Topology
open Schanuel.ShiftedLattice Schanuel.Presentation Schanuel.MovingFlags VolumeComparison PriceSelection
open HodgeBounds.DiagramBounds Seating Arena SeedCompilation PP LimitStates
open OAI.Analysis.Harmonic MeasureTheory
open scoped Alphabet

attribute [local instance] OriginalSpaceLaws.holds FullBand.Core.holds Arena.Facts.holds
  StateSpace.CoreLaw.holds FieldComparison.CentroidCosts.holds GlobalRecentering.holds
variable [Digit] {I : Type} {U : Ultrafilter ℕ} {V : Chapel} {a : ℕ → Hour V I}
    {S : Scale ℕ} {k : LogScale S.U} {N n R : ℕ} {f : HodgeBounds.Format}
    {i : ℕ} {d : Desc a i} {p : Probe d.Y}
    {plan : Plan (a i).SectorChart f.N} {v : Invoice V.RankI f.N}
    {s : SeedCompilation.Stage} {room : SeedCompilation.Room}
    {α H δ B τ A J hi : ℝ}
    {free : (U : Filter ℕ) ≤ atTop} {big : ∀ i, 2 ≤ k.height i}
    {G : Choices a U → ∀ j, ChartGrid a k R j}

local notation "hgt" => k.height i
local notation "t" => Therm.front

open CompositeHeights

variable {T : Tent V} {Q : Post.Scope S.U (Choices a U)}
    {q : ArithmeticGates T (windings plan)} {η : ℝ} {W : Bool → ℝ}
    {M D : ℕ} {X : ℝ}

def SlotTest (gr : Grids free big G) (E : ArchCharts V) (hi : ℝ)
    (scope : Post.Scope S.U (Choices a U))
    (q : ArithmeticGates T (windings plan)) (W : Bool → ℝ) (η J τ : ℝ)
    {F : PacketField (a i).leaf} (r : q.Receipt F.φ M X) : Prop :=
  let ℓ := r.branchAt W
  let g := evaluate q F.φ hgt η
  ∀ (P : ExactCosts.Prices F.K) (book : Book P U) (pick : ∀ j, Pick (a i).leaf j),
  let c : PacketChoices (a i).leaf U := ⟨F,P,book,pick⟩
  let wick := Wick.simple (one_le_two.trans (big i)) free
  ∀ (m : Choices a U) (hm : m i = c) (j : I), scope.good i m →
    let b := site c j wick (big i)
    letI := ThermalInput.regular b.fuel
    letI : Fact (FlagTests.FlagTemplateLaws b.fuel.C) := ⟨c.book.fuel_league wick (c.σ j)⟩
    let song := moved (a := a) (i := i) (gr.chamber_eq E m hm j hi)
      ((ChartGrid.devices E G hi m j).view.sings t k.height f.C i)
    ∃ angle : Spin → ℝ, ∀ z, CastControl
        (slotStudy ℓ (c.σ j) g b.fuel.ink (fun θ => song (swirl (ℓ.S true) θ) (angle θ)) J Therm.front.width z)
        (panelAmp V.RankI f.N J Therm.front.width) (τ^2/33)

set_option maxHeartbeats 950000 in
theorem packet_of_test {gr : Grids free big G} {E : ArchCharts V}
    {N' : ℕ} {budget : ℝ} {fixed : FixedList}
    (acct : Accounts T (a i) hgt (seatCount V f.N) N' budget fixed) (norm : T.normalize = true)
    (fit : plan.Fits hgt) (he : q.e = bandRoot V hgt (seatCount V f.N))
    (ready : ∀ j, (windings plan j).Ready (q.loopData j).kits T.normalize)
    (tune : ∀ j (p : (a i).Choice j), (a i).TunedIn p T.g)
    (hs : Real.exp (-W true) < T.rs) (hz : Real.exp (-W false) < T.rw)
    (hf : ModeEstimates.Fit hgt η W D) (hd : ModeEstimates.Depth T W)
    (ws : W true = hgt ^ d.β)
    (fee : ModeEstimates.fee T D M ≤ N)
    (cost : (ModeEstimates.fee T D M : ℝ) * (X / W true) ≤ B * (a i).leaf.δ * hgt ^ α / hgt ^ d.β)
    {enc : Encore T I} {places : Finset (Option Nat.Primes)}
    (est : q.HodgeEstimate enc hgt (seatCount V f.N) M X places) (hm : 0 < M) (hx : 1 ≤ X)
    (test : ∀ F : PacketField (a i).leaf, ∀ r : q.Receipt F.φ M X,
      SlotTest gr E hi Q q W η J τ (F := F) r) :
    CastPacket gr E hi Q d plan N α B J τ := by
  let := stave
  let := OperatorBounds.holds
  obtain ⟨field,offers⟩ := Stave.letters est hm hx
  refine ⟨field,?_⟩
  intro F hF
  obtain ⟨r,_⟩ := offers F.φ hF
  refine ⟨r.branchAt W, rowModes hgt η, evaluate q F.φ hgt η, ws, hd.pos,
    crew_gate hgt η (big i), prices_gate r hf (hd.pos true) fee cost, ?_⟩
  intro P book pick m eq j good
  obtain ⟨angle,run⟩ := test F r P book pick m eq j good
  let c : PacketChoices (a i).leaf U := ⟨F,P,book,pick⟩
  let wick := Wick.simple (one_le_two.trans (big i)) free
  let b := site c j wick (big i)
  have hp := tune j (pick j)
  exact ⟨angle,q.Basic F.φ hgt η,basic_gate q F.φ hgt η,
    reverb_gate q (big i) hf.pos acct norm fit he ready hp hs hz b r,
    sturdy_gate r hf hd hs hz hp fee,run⟩

end AbsoluteHodge.Bridge.K1
