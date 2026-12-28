module
public import Bridge.CuspFixedHomotopy

/-! A transgression integrand is controlled by its time derivative
when the spatial derivative and input form range over compact sets. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.Disk.Shore.SNC
open OAI.NumberTheory.Transcendence Analytic
open Set Filter Metric Topology
open scoped ContDiff
set_option maxHeartbeats 2300000
variable (E F : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

theorem pull_contract_bound (D B C : ℝ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (u : ℝ), 0 < u →
      ∀ (A : E →L[ℝ] F) (v : F) (a : Ext F), ‖A‖ ≤ D → ‖v‖ ≤ u * B → ‖a‖ ≤ C →
        ‖Ext.pull A (Ext.contract v a)‖ ≤ u * K := by
  let g : ((E →L[ℝ] F) × F × Ext F) → Ext E :=
    fun z => Ext.pull z.1 (Ext.contract z.2.1 z.2.2)
  have cg : Continuous g := by
    apply continuous_iff_continuousAt.mpr
    intro z
    exact (Ext.contDiffAt_pull (r := ∞) contDiffAt_fst
      (Ext.contDiffAt_contract (contDiffAt_fst.comp z contDiffAt_snd)
        (contDiffAt_snd.comp z contDiffAt_snd))).continuousAt
  obtain ⟨K,hK⟩ := ((isCompact_closedBall (0:E →L[ℝ] F) D).prod
    ((isCompact_closedBall (0:F) B).prod (isCompact_closedBall (0:Ext F) C))).exists_bound_of_continuousOn
    cg.continuousOn
  refine ⟨max K 0,le_max_right _ _,?_⟩
  intro u pu A v a hA hv ha
  have hv' : ‖u⁻¹ • v‖ ≤ B := by
    rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr pu.le),inv_mul_le_iff₀ pu]
    exact hv
  have e : Ext.pull A (Ext.contract v a) = u • g (A,u⁻¹ • v,a) := by
    have l : ∀ w, (asCLM (Ext.pull A)) (Ext.contract w a) =
        Ext.pull A (Ext.contract w a) := fun w => asCLM_apply _ _
    dsimp only [g]
    rw [← l,← l,map_smul,LinearMap.smul_apply,map_smul,smul_smul,
      mul_inv_cancel₀ pu.ne',one_smul]
  rw [e,norm_smul,Real.norm_of_nonneg pu.le]
  have k := hK (A,u⁻¹ • v,a) (by simpa [mem_closedBall] using And.intro hA (And.intro hv' ha))
  exact mul_le_mul_of_nonneg_left (k.trans (le_max_left ..)) pu.le

theorem coeff_bound (D B C : ℝ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (u : ℝ), 0 < u →
      ∀ (A : (ℝ × E) →L[ℝ] F) (a : Ext F),
        ‖A.comp (ContinuousLinearMap.inr ℝ ℝ E)‖ ≤ D →
        ‖A (1,0)‖ ≤ u * B → ‖a‖ ≤ C →
        ‖Ext.coeffDt (Ext.pull A a)‖ ≤ u * K := by
  obtain ⟨K,p,h⟩ := pull_contract_bound E F D B C
  refine ⟨K,p,fun u hu A a hA ht ha => ?_⟩
  simpa only [Ext.coeffDt,LinearMap.comp_apply,AlgHom.toLinearMap_apply,Ext.slice,
    Ext.contract_pull,Ext.pull_comp,AlgHom.comp_apply] using h u hu _ _ _ hA ht ha

#print axioms coeff_bound
end AbsoluteHodge.Bridge.Disk.Shore.SNC
