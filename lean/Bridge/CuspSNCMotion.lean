module
public import Bridge.CuspSNCBlock
import Mathlib.Tactic.FieldSimp

/-! First derivative bounds for the shrinking deformation. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.Disk.Shore.SNC
open OAI.NumberTheory.Transcendence Analytic
open Set Filter Metric Topology
open scoped ContDiff NNReal
set_option maxHeartbeats 2400000
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (M : Motion E)
    {u t : ℝ}
namespace Motion

def move (u : ℝ) (p : ℝ × E) := p.2 - p.1 • u • M.v (u⁻¹ • p.2)

theorem move_smooth (u : ℝ) : ContDiff ℝ ∞ (M.move u) := by
  have hv := M.sm
  unfold move
  fun_prop

@[simp] theorem move_start (u : ℝ) (x : E) : M.move u (0,x) = x := by simp [move]

theorem move_dist (pu : 0 < u) (ht : t ∈ uIcc (0:ℝ) 1) (x : E) :
    dist (M.move u (t,x)) x ≤ u * M.K := by
  rw [uIcc_of_le zero_le_one] at ht
  rw [dist_eq_norm,move,sub_right_comm,sub_self,zero_sub,norm_neg,norm_smul,norm_smul,
    Real.norm_of_nonneg ht.1,Real.norm_of_nonneg pu.le]
  exact (mul_le_of_le_one_left (by positivity) ht.2).trans
    (mul_le_mul_of_nonneg_left (M.bd _) pu.le)

theorem move_deriv_time (pu : 0 < u) (t : ℝ) (x : E) :
    ‖fderiv ℝ (M.move u) (t,x) (1,0)‖ ≤ u * M.K := by
  have h := ((M.move_smooth u).differentiable (by simp) (t,x)).hasFDerivAt
  have ht := h.comp (f := fun z => (z,x)) t (hasFDerivAt_prodMk_left t x)
  have he : HasDerivAt (M.move u ∘ (fun z => (z,x))) (-(u • M.v (u⁻¹ • x))) t := by
    simpa only [Function.comp_def,move,one_smul] using
      (((hasDerivAt_id' t).smul_const (u • M.v (u⁻¹ • x))).const_sub x)
  have eq : fderiv ℝ (M.move u) (t,x) (1,0) = -(u • M.v (u⁻¹ • x)) :=
    ht.hasDerivAt.unique he
  rw [eq,norm_neg,norm_smul,Real.norm_of_nonneg pu.le]
  exact mul_le_mul_of_nonneg_left (M.bd _) pu.le

theorem move_lip (pu : 0 < u) (ht : t ∈ uIcc (0:ℝ) 1) :
    LipschitzWith (1+M.K) (fun x => M.move u (t,x)) := by
  rw [uIcc_of_le zero_le_one] at ht
  apply LipschitzWith.of_dist_le_mul
  intro x y
  simp only [move,NNReal.coe_add,NNReal.coe_one,add_mul,one_mul]
  have e (a b c d : E) : dist (a-b) (c-d) ≤ dist a c + dist b d := by
    rw [dist_eq_norm,dist_eq_norm,dist_eq_norm,sub_sub_sub_comm]
    exact norm_sub_le _ _
  apply (e _ _ _ _).trans
  refine add_le_add le_rfl ?_
  rw [dist_smul₀,dist_smul₀,Real.norm_of_nonneg ht.1,Real.norm_of_nonneg pu.le]
  apply (mul_le_of_le_one_left (by positivity) ht.2).trans
  apply (mul_le_mul_of_nonneg_left (M.lip.dist_le_mul _ _) pu.le).trans_eq
  rw [dist_smul₀,Real.norm_of_nonneg (inv_nonneg.mpr pu.le)]
  field_simp

end Motion

theorem block_collapse {I : Type} [Fintype I] {n : ℕ} {x : Block I n}
    (pu : 0 < u) {i : I} (h : ‖x.1 i‖ ≤ u) :
    ((blockMotion I n).move u (1,x)).1 i = 0 := by
  have l : ‖(u⁻¹ • x).1 i‖ ≤ 1 := by
    change ‖u⁻¹ • x.1 i‖ ≤ 1
    rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr pu.le),inv_mul_le_iff₀ pu,mul_one]
    exact h
  rw [Motion.move,blockMotion_v,one_smul]
  change x.1 i - u • clip ((u⁻¹ • x).1 i) = 0
  rw [clip_small l]
  change x.1 i - u • u⁻¹ • x.1 i = 0
  rw [smul_smul,mul_inv_cancel₀ pu.ne',one_smul,sub_self]

#print axioms Motion.move_deriv_time
#print axioms Motion.move_lip
#print axioms block_collapse
end AbsoluteHodge.Bridge.Disk.Shore.SNC
