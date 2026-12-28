module
public import Bridge.CuspLogCut

/-! Products of smooth poles are smooth poles. This permits using the
same exponential estimate without any coordinate compatibility choice. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.Disk.Shore.LogPole
open OAI.NumberTheory.Transcendence Analytic Form
open TopologicalSpace (Opens)
open Set Filter Topology
set_option maxHeartbeats 1950000
variable {X : Type} [TopologicalSpace X] [Plots X] [CManifold X]

def constant (X : Type) [TopologicalSpace X] [Plots X] [CManifold X] : LogPole X := by
  refine ⟨fun _ => 1,fun _ => regAt_const,fun _ => zero_le_one,⊤,fun _ => by simp,
    0,hasDeg_zero _,?_⟩
  rw [map_zero]
  exact (logCurv_hol (U := ⊤) (z := fun _ : X => ((1 : ℝ) : ℂ))
    (fun _ _ => regAt_const) (fun _ _ => by simp)).symm

def times (P Q : LogPole X) : LogPole X := by
  let V : Opens X := P.U ⊓ Q.U
  have vp : V ≤ P.U := inf_le_left
  have vq : V ≤ Q.U := inf_le_right
  have sm (x) : SmoothAt (fun y => ((P.r y * Q.r y : ℝ) : ℂ)) x := by
    simp only [Complex.ofReal_mul]
    exact (P.sm x).mul (Q.sm x)
  have ok (x) : x ∈ V ↔ P.r x * Q.r x ≠ 0 :=
    (and_congr (P.open_iff x) (Q.open_iff x)).trans mul_ne_zero_iff.symm
  refine ⟨fun y => P.r y * Q.r y,sm,fun y => mul_nonneg (P.nn y) (Q.nn y),
    V,ok,P.Ω + Q.Ω,P.deg.add Q.deg,?_⟩
  have hp : SmoothOn (fun x => (P.r x : ℂ)) V := fun x _ => P.sm x
  have hq : SmoothOn (fun x => (Q.r x : ℂ)) V := fun x _ => Q.sm x
  have np (x) (hx : x ∈ V) : (P.r x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ((P.open_iff x).mp (vp hx))
  have nq (x) (hx : x ∈ V) : (Q.r x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ((Q.open_iff x).mp (vq hx))
  rw [map_add]
  erw [← restr_restr vp (le_top : P.U ≤ ⊤) P.Ω,← restr_restr vq (le_top : Q.U ≤ ⊤) Q.Ω,
    P.curv,Q.curv,logCurv_restr,logCurv_restr]
  exact (logCurv_mul hp np hq nq).symm.trans
    (logCurv_congr _ _ _ _ (fun _ _ => (Complex.ofReal_mul ..).symm))

theorem finite_product {I : Type} (P : I → LogPole X) (S : Finset I) :
    ∃ Q : LogPole X, ∀ x, Q.r x = ∏ i ∈ S, (P i).r x := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨constant X,fun x => (Finset.prod_empty).symm⟩
  | @insert i S hi ih =>
    obtain ⟨Q,hQ⟩ := ih
    refine ⟨(P i).times Q,fun x => ?_⟩
    rw [Finset.prod_insert hi,← hQ]
    rfl

#print axioms finite_product
end AbsoluteHodge.Bridge.Disk.Shore.LogPole
