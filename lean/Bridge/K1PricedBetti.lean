module
public import Bridge.K1WindowBand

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


variable {E : ArchCharts V} {D α : ℝ}

theorem transport_band {A B : Arena} {f : Motifs V A} {k h : ℝ}
    (change : A = B) (ok : WindowBand E A f k D ε h J) :
    WindowBand E B (change ▸ f) k D ε h J := by
  subst B
  exact ok

theorem betti_priced {N : ℕ} (plays : ∀ j, (E j).Plays N)
    (norm : T.normalize = true) (lo : 1 ≤ T.C) (hD : 0 ≤ D)
    (uniform : ∀ (m : Choices a U) (x : EvaluationWindow a),
      seesEar (k:=k) big Therm.front E m x → Priced k E D x) :
    BettiEstimates (S:=S) k big a U E α T := by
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
  filter_upwards [k.grows nodes,uniform m x hx _ (mul_pos hδ ep) _ pos J hj] with i geo bands
  intro active serve d fits plan ok q he est F r P book pick hm
  intro wick b pol change z u _ hw cast _
  let j := x.packet i
  let : Fact (FlagTests.FlagTemplateLaws b.fuel.C) := ⟨book.fuel_league wick (F.sel (pick j))⟩
  have tuned := active.tuned j (x.pick i)
  have house : House T (a i) := ⟨serve.stage,fun h => by simp [norm] at h⟩
  have hear := serve.acct.hears he ((lineup serve.two ok.plan).band z) tuned
  obtain ⟨d₀,budget,close⟩ := transport_band change bands z.1 (plan.bin z).r
  let marks : ∀ j, b.fuel.A ((windings plan z).Tag j) := fun _ => d₀
  have price : EligibleBand (windings plan z) b.fuel E (change ▸ x.motifs i) marks D (δ*η) :=
    fun _ => budget
  exact betti_coordinates hear house tuned norm (est.valid z) lo hi price bound
    (fun c => hit c serve.stage.toAdmissibleStage) hj (close b.fuel.ink.G) (route_le T z.1)
    (geo u serve.stage.toAdmissibleStage tuned hw _)

#print axioms betti_priced
end AbsoluteHodge.Bridge.K1
