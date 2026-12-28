module
public import Bridge.K1VariableShot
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

theorem moving_phase (hp : a.TunedIn p t.g) {hd : Depth t S} (hs : Real.exp (-S true) < t.rs)
    {v : t.Eye} {x : Circle} {P A : ℝ}
    (h : (q.loopData z).Acoustic p c.fuel k η n (rim (S true) x) hd v P A)
    (cheap : ∀ᶠ i in atTop, (r.branchAt S).Sturdy (p.σ.comp φ) (VolumeComparison.tick i) δ
       (evaluate q φ k η n z i)) (w : ℕ → Circle) :
    turned (r.branchAt S) (p.σ.comp φ) (evaluate q φ k η) c.fuel.ink J T z n
      (fun i => DiagramBounds.pair x (w i)) =
      run (h.polished.phase w) (Rect.operand (hallO c.fuel.C _)
        (c.fuel.stepRead n (windings plan z).rack.partition J (J+T)) (hallO c.fuel.C _)) := by
  let ℓ := r.branchAt S
  let σ := p.σ.comp φ
  let θ := fun i => DiagramBounds.pair x (w i)
  let B := evaluate q φ k η n z
  let port := fun i : ℕ => ℓ.port σ (θ i)
  have hb : ∀ᶠ i in c.pod.b.U, ℓ.Sturdy σ (c.pod.b.t i) δ (B i) := by
    rw [c.tick]
    exact cheap.filter_mono c.free
  have hr : ∀ᶠ i in c.pod.b.U, (port i).Rated (c.pod.b.t i) δ (B i) :=
    hb.mono fun _ k => (k _).1
  let a := varied ℓ σ (evaluate q φ k η) c.fuel.ink θ n z
  have flat : a.Flat := by
    apply Mov.flat_of_det
    filter_upwards [hb] with i hi
    have tr := pilot_spec (m := c.pod.b.arch) (p := port) (A := B) hr (hi (θ i)).1.qualified
    change ‖((pilot c.pod.b.arch port _ B).mat i).det‖ = 1
    rw [←hereGL_val,tr.2.1]
    exact (hi (θ i)).2
  have eq : ∀ᶠ i in c.fuel.C.U, (a.toAdmissibleGate flat).mat i = (h.polished.phase w).mat i := by
    filter_upwards [hb] with i hi
    have tr := pilot_spec (m := c.pod.b.arch) (p := port) (A := B) hr (hi (θ i)).1.qualified
    exact tr.2.1.trans (annular_eval (z:=z) (c:=c) r hp hd hs v x (w i) i)
  have act := AdmissibleGate.run_congr (C := c.fuel.C) eq
    (Rect.operand (hallO c.fuel.C _) (c.fuel.stepRead n (windings plan z).rack.partition J (J+T))
      (hallO c.fuel.C _))
  exact (Mov.run_toHatch (C:=c.fuel.C) a flat _).symm.trans act

#print axioms moving_phase
end AbsoluteHodge.Bridge.K1
