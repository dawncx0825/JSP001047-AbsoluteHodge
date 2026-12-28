module
public import Bridge.CuspSNCMotion
public import Bridge.CuspSNCNorm

/-! Uniform control of the moving cylinder on arbitrary smooth plots. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.Disk.Shore.SNC.Motion
open OAI.NumberTheory.Transcendence Analytic
open Set Filter Metric Topology
open scoped ContDiff NNReal
set_option maxHeartbeats 2600000
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (M : Motion F)
    {u t : ℝ} {x : E} {q : E → F}

theorem time_bound (pu : 0 < u) (t : ℝ) (hq : DifferentiableAt ℝ q x) :
    ‖fderiv ℝ (M.move u ∘ Prod.map id q) (t,x) (1,0)‖ ≤ u * M.K := by
  rw [fderiv_comp (t,x) ((M.move_smooth u).differentiable (by simp) _)
    ((hasFDerivAt_id t).prodMap (t,x) hq.hasFDerivAt).differentiableAt,
    ((hasFDerivAt_id t).prodMap (t,x) hq.hasFDerivAt).fderiv]
  simpa using M.move_deriv_time pu t (q x)

theorem space_bound (pu : 0 < u) (ht : t ∈ uIcc (0:ℝ) 1) (hq : DifferentiableAt ℝ q x) :
    ‖(fderiv ℝ (M.move u ∘ Prod.map id q) (t,x)).comp (ContinuousLinearMap.inr ℝ ℝ E)‖ ≤
      ((1+M.K : ℝ≥0):ℝ) * ‖fderiv ℝ q x‖ := by
  let g := M.move u ∘ Prod.map id q
  have dh : DifferentiableAt ℝ g (t,x) :=
    ((M.move_smooth u).differentiable (by simp) _).comp (t,x)
      ((hasFDerivAt_id t).prodMap (t,x) hq.hasFDerivAt).differentiableAt
  have e := dh.hasFDerivAt.comp (f := Prod.mk t) x (hasFDerivAt_prodMk_right t x)
  let m := fun z => M.move u (t,z)
  have dm : DifferentiableAt ℝ m (q x) :=
    ((M.move_smooth u).differentiable (by simp) _).comp (q x)
      (hasFDerivAt_prodMk_right t (q x)).differentiableAt
  have l : (fderiv ℝ g (t,x)).comp (ContinuousLinearMap.inr ℝ ℝ E) =
      (fderiv ℝ m (q x)).comp (fderiv ℝ q x) :=
    e.unique (dm.hasFDerivAt.comp x hq.hasFDerivAt)
  rw [l]
  exact (ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul_of_nonneg_right
    (norm_fderiv_le_of_lipschitz ℝ (M.move_lip pu ht)) (norm_nonneg _))

#print axioms space_bound
#print axioms time_bound
end AbsoluteHodge.Bridge.Disk.Shore.SNC.Motion
