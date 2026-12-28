module
public import Bridge.CuspSNCJacobian
public import Bridge.CuspSNCWindow

/-! The primitive and the homotopy of the derivative are both
uniformly small in every tested chart. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.Disk.Shore.SNC.Window
open OAI.NumberTheory.Transcendence Analytic Form
open Set Filter Metric Topology
open TopologicalSpace (Opens)
open scoped ContDiff NNReal
set_option maxHeartbeats 3300000
variable {X E B : Type} [TopologicalSpace X] [Plots X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [Plots E] [IsSmoothModel E] {M : Motion E} {e : Chart X E}
    (W : Window M e) (α : Form X)
    [NormedAddCommGroup B] [NormedSpace ℝ B] [FiniteDimensional ℝ B]
    [Plots B] [IsSmoothModel B] {p : B → X} {z : B}

theorem K_bound (hp : Tests W.U p z) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ y in 𝓝 z,
      ∀ (u : ℝ) (pu : 0 < u) (hu : u ≤ W.δ), ‖((W.hom pu hu).K α).eval p y‖ ≤ u*C := by
  let q := (fun x => e x) ∘ p
  have hq : SmoothAt q z := (e.smoothAt (W.sub hp.mem)).comp hp.smoothAt
  have c : ContinuousOn (α.eval e.symm) W.k := fun y hy =>
    ((α.contDiffAt_eval (show Tests ⊤ e.symm y from ⟨e.symm.smoothAt (W.inside hy),trivial⟩)).continuousAt).continuousWithinAt
  obtain ⟨R,bd⟩ := W.cmp.exists_bound_of_continuousOn c
  let L := ‖fderiv ℝ q z‖ + 1
  have hL : ∀ᶠ y in 𝓝 z, ‖fderiv ℝ q y‖ < L :=
    (hq.contDiffAt.fderiv_right (m := 0) (by simp)).continuousAt.norm.eventually
      (gt_mem_nhds (lt_add_one _))
  obtain ⟨C,pC,hC⟩ := coeff_bound B E (((1+M.K : ℝ≥0):ℝ) * L) M.K R
  refine ⟨C,pC,?_⟩
  filter_upwards [hp.eventually,hq.eventually,hL] with y hy qy ly
  intro u pu hu
  rw [(W.hom pu hu).eval_K α hy,Ext.transgress]
  apply (intervalIntegral.norm_integral_le_of_norm_le_const (C := u*C) ?_).trans_eq
  · simp
  intro t ht₀
  have ht := uIoc_subset_uIcc ht₀
  let g := M.move u ∘ Prod.map id q
  have qs : SmoothAt q y := qy
  have hq₂ : SmoothAt (q ∘ Prod.snd) (t,y) := qs.comp (f := Prod.snd) (x := (t,y)) regAt_snd
  have hg : SmoothAt g (t,y) := (smoothAt_of_contDiff (M.move_smooth u)).comp
    (f := Prod.map id q) (x := (t,y)) (regAt_fst.prodMk hq₂)
  have hk : g (t,y) ∈ W.k := W.moves pu hu ht hy.mem
  have test : Tests ⊤ e.symm (g (t,y)) := ⟨e.symm.smoothAt (W.inside hk),trivial⟩
  change ‖Ext.coeffDt (α.eval (e.symm ∘ g) (t,y))‖ ≤ u*C
  rw [α.eval_comp test hg]
  exact hC u pu _ _ ((M.space_bound pu ht qy.differentiableAt).trans
    (mul_le_mul_of_nonneg_left ly.le (by positivity))) (M.time_bound pu t qy.differentiableAt)
    (bd _ hk)

#print axioms K_bound
end AbsoluteHodge.Bridge.Disk.Shore.SNC.Window
