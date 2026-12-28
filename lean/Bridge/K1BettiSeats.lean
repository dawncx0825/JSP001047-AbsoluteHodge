module
public import Bridge.K1BettiPaths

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

variable {U : Ultrafilter ℕ} {a : ℕ → Hour V I}
    {S : Scale ℕ} {k : LogScale S.U} {f : HodgeBounds.Format} {i : ℕ}
    {plan : Plan (a i).SectorChart f.N} {τ : ℝ}
    {big : ∀ i, 2 ≤ k.height i} {q : ArithmeticGates T (windings plan)}
    {M : ℕ} {X : ℝ} {W : Bool → ℝ} {F : PacketField (a i).leaf}
    {P : ExactCosts.Prices F.K} {book : Book P U} {pick : ∀ j, Pick (a i).leaf j}
    {x : EvaluationWindow a}

theorem ear_paths_of_betti (r : q.Receipt F.φ M X)
    (agree : F.sel (x.pick i) = F.sel (pick (x.packet i)))
    (active : Engagement T (a i)) (serve : Service T (a i) (k.height i) (seatCount V f.N) M X ∅)
    (fit : plan.Fits (k.height i)) (he : q.e = bandRoot V (k.height i) (seatCount V f.N))
    (valid : ∀ z, (q.loopData z).Valid)
    (hs : Real.exp (-W true) < T.rs) (hw : W false = f.C * k.height i)
    (test : BettiSeats (S:=S) L C δ k big q W η J τ F book pick x) :
    EarPaths (S:=S) L C δ k big q W η J τ (F:=F) r book pick x := by
  intro wick b pol change song hd
  let j := x.packet i
  let : Fact (FlagTests.FlagTemplateLaws b.fuel.C) := ⟨book.fuel_league wick (F.sel (pick j))⟩
  let D := hd.annulusPair T.eye q.e
  obtain ⟨angle,hθ⟩ := phase_angle D
  refine ⟨fun w => angle (w false),?_⟩
  intro z θ
  let s := rim (W true) (θ true)
  let a₀ := sectorW (W false) (angle (θ false))
  have hw₀ : ‖MarkedSystems.Puiseux.q a₀‖ = Real.exp (-W false) := norm_sectorW ..
  have hs₀ : ‖s‖ = Real.exp (-W true) := by simp [s,rim,Complex.norm_exp]
  let u : T.Seat := ⟨(s,a₀),hs₀.trans_lt hs,hw₀.trans_lt (hd.w.trans (T.c_lt.trans T.c'_rw))⟩
  have root : u.root q.e = D.phase (θ false) := hθ _
  have tuned := active.tuned j (x.pick i)
  have hear := serve.acct.hears he ((lineup serve.two fit).band z) tuned
  have house : House T (a i) := ⟨serve.stage,fun h => by simp [serve.norm] at h⟩
  obtain ⟨cast,hy⟩ := perch_cast (active.acts j (x.pick i)) serve.stage.toAdmissibleStage
    (V.oneBlock z.1) u
  have h := paths_of_betti hear house tuned (valid z)
    (test wick pol change z u hs₀ hw₀ cast (hy ()))
  have hg := gong_agree (z:=z) (c:=b) (η:=η) r tuned (active.tuned j (pick j))
    agree hd hs T.eye (θ true) (θ false)
  dsimp only at hg
  rw [root] at h
  have yy : cast.y () = (a i).perch (x.pick i) z.1 s
      (MarkedSystems.Puiseux.q (sectorW (f.C * k.height i) (angle (θ false)))) := by
    rw [← hw]
    exact hy ()
  have seed := seed_performance (J:=J) (x.pick i) change b.fuel.ink.G Therm.front (x.motifs i)
    plan z s (f.C * k.height i) (angle (θ false)) cast.y yy
  have seed' : thaw b.fuel.ink.G J (plan.light V.RankI z (song s (angle (θ false)))) =
      (windings plan z).performance b.fuel.ink.G Therm.front J (change ▸ x.motifs i)
        (x.pick i) u.s u.z cast.y := by
    refine seed.trans ?_
    change _ = (windings plan z).performance _ _ _ _ _ s (sectorW (W false) _) _
    rw [hw]
  rw [← seed'] at h
  rw [← hg]
  exact h

#print axioms ear_paths_of_betti
end AbsoluteHodge.Bridge.K1
