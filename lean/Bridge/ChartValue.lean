module
public import Bridge.ChartGate
import OAI.NumberTheory.Transcendence.Geo.Point.AChart
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.Affine.Pencil.Chart
open AlgebraicGeometry CategoryTheory Limits Set Topology
open OAI.NumberTheory.Transcendence MumfordTate.M Betti SFT
open Scheme.Hom Scheme.pt Analytic MumfordTate.M.Pencil
set_option maxHeartbeats 520000
variable {ι : Type} [Fintype ι] {Y : SchFT ℂ}
local notation "V" => Params ι ℂ

open LineBundle Disk.Arc
variable {K : Type} [CommRing K] {X : SchFT K} {L : X.X.Line}

variable {d : Option ι → X.X.Raw} (S : System X L d)
  (b : Y.X ⟶ X.X) (hb : ∀ z, IsUnit (d none (b z)))

theorem value_cont (R : Perturbation ι Y) (v : ι → ℂ) :
    Continuous (value R v) :=
  continuous_iff_continuousAt.mpr fun _ =>
    (Scheme.pt.continuousAt_eval (R.reg_fiber v _ trivial)).comp continuousAt_subtype_val

theorem solves (v : ι → ℂ) (x : Y.ratPt) (t : ℂ) :
    (∑ i, component (v,t) i * (b.pt x.val).eval (d i)) = 0 ↔
    t = value (perturb S b hb) v x := by
  have ne : (b.pt x.val).eval (d none) ≠ 0 := by
    rw [eval_ne_zero_iff,support_pt]
    exact hb _
  have hv : value (perturb S b hb) v x =
      - (∑ i, v i * (b.pt x.val).eval (d (some i))) / (b.pt x.val).eval (d none) := by
    simp only [value,Perturbation.fiber,perturb,zero_add,linCombo,map_sum,map_mul,eval_spCoord,
      x.property,Sp.toRingHom_pt,RingHom.id_apply,← Scheme.pt.eval_pt,map_neg,Scheme.pt.eval_rinv,
      div_eq_mul_inv,Finset.sum_mul,← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [Fintype.sum_option,hv,eq_div_iff ne,add_eq_zero_iff_eq_neg]
  rfl

#print axioms solves
end AbsoluteHodge.Bridge.Affine.Pencil.Chart
