module
public import Bridge.K1Voices

@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.K1
open OAI.NumberTheory.Transcendence PeriodBounds HodgeBounds FourierGates Filter Topology
open Schanuel.Circuit Schanuel.ShiftedLattice Schanuel.Presentation Schanuel.MovingFlags VolumeComparison PriceSelection
open HodgeBounds.DiagramBounds Seating Arena SeedCompilation PP LimitStates
open OAI.Analysis.Harmonic MeasureTheory
open Puiseux MarkedSystems ShearCalibration
open scoped Alphabet
attribute [local instance] OriginalSpaceLaws.holds FullBand.Core.holds Arena.Facts.holds
  StateSpace.CoreLaw.holds FieldComparison.CentroidCosts.holds GlobalRecentering.holds
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 240000

variable [Digit] {I : Type} {V : Chapel} {T : Tent V} {J C ε δ η : ℝ} {L : ℕ}

/-- Both operators, the label change and the target state are prescribed. -/
def BettiPaths {a : Hour V I} {j : I} {p : a.Choice j} {B : TestBlocks V}
    {W : WindingLayout B a} {e : ℕ+} (m : W.LoopData T e)
    {u : T.Seat} (c : B.Cast p u) {F : ThermalInput} [F.Policy]
    [Fact (FlagTests.FlagTemplateLaws F.C)] (r : F.SynchronizedShift F.A)
    (f : MarkingTests V F.A) (L : ℕ) (C ε δ J η : ℝ) : Prop :=
  ∃ x : F.A (W.X × W.Y), Caps Therm.front.l Therm.front.u x ∧
    (∀ rev, Trail (Lane F η Therm.front C (δ*η)) L x x (betti_loops m c F η rev)) ∧
    dist (run (lead (W.relabel p u.s u.z c.y)) (debut r.G Therm.front J x))
      (W.performance r.G Therm.front J f p u.s u.z c.y ⊠ W.rack.bill r.G Therm.front J) ≤
        ε/5 * √(Real.log F.k)

theorem paths_of_betti {a : Hour V I} {j : I} {p : a.Choice j} {B : TestBlocks V}
    {W : WindingLayout B a} {e : ℕ+} {m : W.LoopData T e}
    {u : T.Seat} {c : B.Cast p u} {F : ThermalInput} [F.Policy]
    [Fact (FlagTests.FlagTemplateLaws F.C)] {r : F.SynchronizedShift F.A}
    {f : MarkingTests V F.A} (D : W.Hears T p e) (house : House T a)
    (hp : a.TunedIn p T.g) (valid : m.Valid)
    (h : BettiPaths m c r f L C ε δ J η) :
    PathsAt Therm.front L C ε δ J (m.gong F η p u.s (fun _ => u.root e)) r
      (W.performance r.G Therm.front J f p u.s u.z c.y) (W.rack.bill r.G Therm.front J) := by
  obtain ⟨x,cap,walk,near⟩ := h
  exact ⟨x,cap,betti_loops m c F η,walk,W.relabel p u.s u.z c.y,
    fun n => .of_forall (gong_render m c F η D house hp valid n),near⟩

variable {U : Ultrafilter ℕ} {a : ℕ → Hour V I}
    {S : Scale ℕ} {k : LogScale S.U} {f : HodgeBounds.Format} {i : ℕ}
    {plan : Plan (a i).SectorChart f.N} {τ : ℝ}
    {big : ∀ i, 2 ≤ k.height i} {q : ArithmeticGates T (windings plan)}
    {M : ℕ} {X : ℝ} {W : Bool → ℝ} {F : PacketField (a i).leaf}
    {P : ExactCosts.Prices F.K} {book : Book P U} {pick : ∀ j, Pick (a i).leaf j}
    {x : EvaluationWindow a}

def BettiSeats (L : ℕ) (C δ : ℝ) (k : LogScale S.U) (big : ∀ i, 2 ≤ k.height i)
    (q : ArithmeticGates T (windings plan)) (W : Bool → ℝ) (η J τ : ℝ)
    (F : PacketField (a i).leaf) {P : ExactCosts.Prices F.K}
    (book : Book P U) (pick : ∀ j, Pick (a i).leaf j) (x : EvaluationWindow a) : Prop :=
  let c : PacketChoices (a i).leaf U := ⟨F,P,book,pick⟩
  ∀ wick : Wick (k.height i) U,
    let b := site c (x.packet i) wick (big i)
    letI : Fact (FlagTests.FlagTemplateLaws b.fuel.C) := ⟨c.book.fuel_league wick (c.σ (x.packet i))⟩
    ∀ (_ : b.fuel.Policy) (change : x.arch i = b.fuel.A),
    ∀ (z : V.J × Fin f.N) (u : T.Seat), ‖u.s‖ = Real.exp (-W true) → ‖MarkedSystems.Puiseux.q u.z‖ = Real.exp (-W false) →
    ∀ cast : (V.oneBlock z.1).Cast (x.pick i) u,
      cast.y () = (a i).perch (x.pick i) z.1 u.s (MarkedSystems.Puiseux.q u.z) →
      BettiPaths (q.loopData z) cast b.fuel.ink (change ▸ x.motifs i) L C
        (tolerance (panelAmp V.RankI f.N J Therm.front.width) (τ^2/33)) δ J η

#print axioms paths_of_betti
end AbsoluteHodge.Bridge.K1
