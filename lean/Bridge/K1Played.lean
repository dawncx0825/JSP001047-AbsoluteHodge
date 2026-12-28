module
public import Bridge.K1SoloIdeal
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
attribute [local instance] OriginalSpaceLaws.holds gate_primed stave
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 210000

variable {K : Type} [Field K] {ℓ : PrescribedBranch K} {σ : K →+* ℂ}
    {k δ J T η : ℝ} {c : GateScale k} {θ : Spin}

theorem pilot_matrix {X : Reg ℕ} {g : Fleet Bool K X}
    (cheap : ∀ᶠ i in atTop, ℓ.Sturdy σ (VolumeComparison.tick i) δ (g i)) (θ : Spin) :
    ∀ᶠ i in c.pod.b.U, (ℓ.play c.pod.b σ (fun _ => θ) X g).mat i =
      evalM σ (tint ℓ.e ℓ.S θ) (g i).val := by
  let p := fun _ : ℕ => ℓ.port σ θ
  have h : ∀ᶠ i in c.pod.b.U, ℓ.Sturdy σ (c.pod.b.t i) δ (g i) := by
    rw [c.tick]
    exact cheap.filter_mono c.free
  have hr : ∀ᶠ i in c.pod.b.U, (p i).Rated (c.pod.b.t i) δ (g i) :=
    h.mono fun _ k => (k _).1
  filter_upwards [h] with i hi
  have tr := pilot_spec (m := c.pod.b.arch) (p := p) (A := g) hr (hi θ).1.qualified
  exact tr.2.1

variable [Digit] {V : Chapel} {I : Type} {a : Hour V I} {N M D : ℕ}
    {plan : Plan a.SectorChart N} {t : Tent V} {q : ArithmeticGates t (windings plan)}
    [NumberField K] {φ : K →+* qbar} {S : Bool → ℝ} {X : ℝ} (r : q.Receipt φ M X)
    {j : I} {p : a.Choice j} {z : V.J × Fin N} {n : ℕ}

theorem annular_eval (hp : a.TunedIn p t.g) (hd : Depth t S)
    (hs : Real.exp (-S true) < t.rs) (v : t.Eye) (x w : Circle) (i : ℕ) :
    evalM (p.σ.comp φ) (tint (r.branchAt S).e (r.branchAt S).S (pair x w))
      (evaluate q φ k η n z i).val =
    ((q.loopData z).ballad c.fuel p k η n (rim (S true) x)
      i ((hd.annulusPair v q.e).phase w)).val := by
  let u := tint (CompositeHeights.mesh q.e) S (pair x w)
  have hω : ‖u false‖ ^ q.e.val = Real.exp (-S false) :=
    Jet.norm_tint_pow (CompositeHeights.mesh q.e) S (pair x w) false
  have aud : t.Audible q.e (u true) (u false) := by
    refine ⟨?_,norm_pos_iff.mp (by simp [u,norm_tint]),hω.trans_lt
      (hd.w.trans (t.c_lt.trans t.c'_rw))⟩
    rw [← Jet.norm_tint_pow (CompositeHeights.mesh q.e) S (pair x w) true] at hs
    simpa [u,CompositeHeights.mesh,fuse] using hs
  let d := ModeEstimates.count k η n Nat.succ i
  have tone := (r.listen z p hp).tone _ _ aud (pageLen Nat.succ n) i d
  have arg : fuse (u true) (u false) =
      tint (r.branchAt S).e (r.branchAt S).S (pair x w) := by
    rw [(r.branchAt S).e_eq_mesh]
    funext b
    cases b <;> rfl
  have eq : upU φ (evaluate q φ k η n z i) = (q.loopData z).u (pageLen Nat.succ n) i d :=
    (r.split z).up _ _ _
  have uz : u true = rim (S true) x := by
    simp [u,Puiseux.tint,Puiseux.rad,CompositeHeights.mesh,fuse,DiagramBounds.pair,rim]
  have uw : u false = (hd.annulusPair v q.e).phase w := by
    simp [u,Puiseux.tint,Puiseux.rad,CompositeHeights.mesh,fuse,DiagramBounds.pair,PairedAnnuli.phase,
      PairedAnnuli.low,Depth.annulusPair,neg_div]
  rw [← arg,← evalM_up,← upU_val,eq,tone.eval,uz,uw]
  rfl

#print axioms pilot_matrix
#print axioms annular_eval
end AbsoluteHodge.Bridge.K1
