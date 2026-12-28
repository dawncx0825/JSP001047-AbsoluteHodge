module
public import Bridge.K1VariableGate
import Bridge.K1Origin
public import Bridge.K1AnnularRMS
import OAI.NumberTheory.Transcendence.VolumeComparison.GateCompiler.PacketBounds
import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.Jet.CircleTransport

@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.K1
open OAI.NumberTheory.Transcendence PeriodBounds HodgeBounds FourierGates Filter
open Schanuel.Circuit Schanuel.Presentation VolumeComparison Puiseux
open HodgeBounds.DiagramBounds Seating AnnularComparison ModeEstimates CompositeHeights
open OAI.Analysis.Harmonic MeasureTheory
open scoped Alphabet OAI.Analysis.Harmonic
open Schanuel.ShiftedLattice Schanuel.MovingFlags PriceSelection Arena SeedCompilation PP LimitStates
attribute [local instance] FullBand.Core.holds Arena.Facts.holds StateSpace.CoreLaw.holds FieldComparison.CentroidCosts.holds GlobalRecentering.holds
attribute [local instance] OriginalSpaceLaws.holds gate_primed stave
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 210000

variable {K : Type} [Field K] {ℓ : PrescribedBranch K} {σ : K →+* ℂ}
    {k δ J T η : ℝ} {c : GateScale k} {θ : Spin}

variable [Digit] {V : Chapel} {I : Type} {a : Hour V I} {N M D : ℕ}
    {plan : Plan a.SectorChart N} {t : Tent V} {q : ArithmeticGates t (windings plan)}
    [NumberField K] {φ : K →+* qbar} {S : Bool → ℝ} {X : ℝ} (r : q.Receipt φ M X)
    {j : I} {p : a.Choice j} {z : V.J × Fin N} {n : ℕ}

variable [c.fuel.Policy] [Fact (FlagTests.FlagTemplateLaws c.fuel.C)]

open Topology
attribute [local instance] present_slides

theorem audible_console (hp : a.TunedIn p t.g) (ha : a.Acts p t.g)
    {hd : Depth t S} (hs : Real.exp (-S true) < t.rs)
    (hj : 0 ≤ J) (ht : 0 ≤ T) {v : t.Eye} {x : Circle} {P A ε ρ : ℝ}
    (h : (q.loopData z).Acoustic p c.fuel k η n (rim (S true) x) hd v P A)
    (cheap : ∀ᶠ i in atTop, (r.branchAt S).Sturdy (p.σ.comp φ) (VolumeComparison.tick i) δ
       (evaluate q φ k η n z i))
    (rev : Jet.Reverb D ε ρ (signal k n) (r.branchAt S) (p.σ.comp φ) c.pod (q.Basic φ k η n)) :
    let b := hd.annulusPair v q.e
    let L := windings plan z
    ∃ (C : Console c.fuel (L.stageAx c.fuel k η n)) (u : C.Valid b),
      C.A = A ∧ C.Exact ∧ C.Aimed b ∧ C.Stable b ∧
      (∀ l, Continuous (fun w => u.phase (fun _ => w) l)) ∧ PhaseLimit u ∧
      Real.sqrt 2 * TorchScene.amp c.fuel n L.rack.partition J (J+T) ≤ C.dtan +
        idealErr (Nat.card (AllReal (V.oneBlock z.1).rank)) (t.peak (V.oneBlock z.1)) k n (J+T) ∧
      ∀ θ, dist (u.phase θ false) (u.phase θ true) =
        Rect.shift (h.polished.phase θ) (hallO c.fuel.C _)
          (c.fuel.stepRead n L.rack.partition J (J+T)) (hallO c.fuel.C _) := by
  intro b L
  let step := Slide.step c.fuel n L.rack.partition J (J+T)
  let β := L.beta t p (rim (S true) x) v.z
  let perm := L.sweepPerm c.fuel t k η n β
  have fine : step.Fine := Slides.step Fact.out n L.rack.partition J (J+T)
  have law := Slides.solo h.polished perm fine
  have fluid := turn_fluid (c:=c) (I:=c.fuel.ink) (z:=z) hj ht (basic_gate q φ k η n) rev
  have cp : Continuous (DiagramBounds.pair x) :=
    continuous_pair.comp (show Continuous (fun w : Circle => (x,w)) from continuous_const.prodMk continuous_id')
  have eq (θ : ℕ → Circle) : law.valid.phase θ true =
      turned (r.branchAt S) (p.σ.comp φ) (evaluate q φ k η) c.fuel.ink J T z n
        (fun i => DiagramBounds.pair x (θ i)) :=
    (law.at_phase θ).2.trans (moving_phase (J:=J) (T:=T) r hp hs h cheap θ).symm
  refine ⟨_,law.valid,rfl,law.exact,law.aimed (h.fast ha),law.stable h.deckOne,?_,?_,?_,?_⟩
  · rintro (_|_)
    · simp_rw [fun θ => (law.at_phase θ).1]
      exact continuous_const
    · simp_rw [eq]
      exact fluid.continuous.comp cp
  · intro θ w hw l
    cases l
    · rw [(law.at_phase θ).1,(law.at_phase _).1]
    · rw [eq,eq]
      exact fluid.agrees (cp.continuousAt.tendsto.comp hw)
  · rw [law.tan]
    exact solo_ideal (L:=L) (one_lt_two.trans_le c.large) hj ht t k η n β
  · intro θ
    rw [(law.at_phase θ).1,(law.at_phase θ).2]
    rfl

#print axioms audible_console
end AbsoluteHodge.Bridge.K1
