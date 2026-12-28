module
public import Bridge.ScreenPPFog

/-! Uniformly linear gauge errors in the cusp parameter are negligible in all three scales. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.Disk.LineSource
open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems Puiseux HodgeBounds SchwarzBounds
open Matrix Filter PP Schanuel.MovingFlags LimitStates FlagInterpolation Topology
open scoped Matrix.Norms.Operator
variable {u : Ultrafilter ℕ} {k : LogScale u} {C d K : ℝ} {n : Type} [Fintype n] [DecidableEq n]

lemma entry_op (A : Matrix n n ℂ) (i j : n) : ‖A i j‖ ≤ ‖A‖ := by
  simpa [Matrix.mulVec_single,Pi.norm_single] using
    (norm_le_pi_norm (A *ᵥ Pi.single j 1) i).trans (Matrix.linfty_opNorm_mulVec _ _)

lemma residue {E : ℕ → Matrix n n ℂ} (hc : 0 < C) (hd : d < C)
    (he : ∀ᶠ i in u, ‖E i - 1‖ ≤ K * Real.exp (-(C * k.height i)))
    (ξ : Splits) (r : Fin 3) :
    MarginError k ξ d r (matrixGerm u E - 1) := by
  obtain ⟨e,hed,hec⟩ := exists_between (max_lt hd hc)
  rw [← matrixGerm_one u,← matrixGerm_sub]
  intro a b
  apply Mist.haze _ ((le_max_left ..).trans_lt hed)
  apply Mist.of_bound _ ((le_max_right ..).trans_lt hed)
  rw [matrixGerm_apply,k.bound_seqGerm]
  have h := Real.tendsto_exp_atTop.comp (k.grows.const_mul_atTop (sub_pos.mpr hec))
  filter_upwards [he,h.eventually (eventually_ge_atTop K)] with i hi hi'
  apply ((entry_op _ a b).trans hi).trans
  apply (mul_le_mul_of_nonneg_right hi' (Real.exp_pos _).le).trans
  simp only [Function.comp_apply,← Real.exp_add]
  exact le_of_eq (congrArg _ (by ring))

lemma ray_q (hc : 0 < C) (θ : ℕ → ℝ) : Tendsto (fun i => q (ray k C θ i)) u (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  simpa only [ray,strip,q_shift,norm_sectorW,Function.comp_apply] using!
    Real.tendsto_exp_neg_atTop_nhds_zero.comp (k.grows.const_mul_atTop hc)

lemma residue_unit {E : ℕ → Matrix n n ℂ} (hc : 0 < C)
    (he : ∀ᶠ i in u, ‖E i - 1‖ ≤ K * Real.exp (-(C * k.height i))) :
    ∀ᶠ i in u, IsUnit (E i) := by
  have t : Tendsto E u (𝓝 1) := by
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    exact squeeze_zero' (.of_forall fun _ => norm_nonneg _) he (by
      simpa only [Function.comp_apply,mul_zero] using!
        (Real.tendsto_exp_neg_atTop_nhds_zero.comp (k.grows.const_mul_atTop hc)).const_mul K)
  exact t.eventually (Units.isOpen.mem_nhds isUnit_one)

end AbsoluteHodge.Bridge.Disk.LineSource
