module
public import Bridge.K1Packet
public import Bridge.K1Venue

/-! Apply the normalized venue to the requested physical packet. -/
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

set_option maxHeartbeats 950000 in
theorem service_packet {gr : Grids free big G} {E : ArchCharts V}
    {fixed : FixedList} (serve : Service T (a i) hgt (seatCount V f.N) M X fixed)
    (fit : plan.Fits hgt)
    (tune : ∀ j (p : (a i).Choice j), (a i).TunedIn p T.g)
    (hs : Real.exp (-W true) < T.rs) (hz : Real.exp (-W false) < T.rw)
    (hf : ModeEstimates.Fit hgt η W D) (hd : ModeEstimates.Depth T W)
    (ws : W true = hgt ^ d.β)
    (fee : ModeEstimates.fee T D M ≤ N)
    (cost : (ModeEstimates.fee T D M : ℝ) * (X / W true) ≤ B * (a i).leaf.δ * hgt ^ α / hgt ^ d.β)
    (test : ∀ q : ArithmeticGates T (windings plan), q.e = bandRoot V hgt (seatCount V f.N) →
      q.HodgeEstimate (windEncore T I) hgt (seatCount V f.N) M X fixed →
      ∀ F : PacketField (a i).leaf, ∀ r : q.Receipt F.φ M X,
        SlotTest gr E hi Q q W η J τ (F := F) r) :
    CastPacket gr E hi Q d plan N α B J τ := by
  obtain ⟨q,he,est⟩ := serve.exact_root (windings plan) (lineup serve.two fit)
  exact packet_of_test serve.acct serve.norm fit he (fun j => (est.valid j).ready)
    tune hs hz hf hd ws fee cost est serve.pos serve.low (test q he est)

end AbsoluteHodge.Bridge.K1
