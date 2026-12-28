module
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A smooth ramp in logarithmic coordinates with a quantitative
derivative bound. Reuses the transition chosen in the upstream
SurfaceEnergy/WeakCalculus/LogAnnuli proof of cutoff_log. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.Disk.Shore
open Filter Topology Real Set
open scoped ContDiff
set_option maxHeartbeats 1900000

theorem glue_deriv (x : ℝ) :
    HasDerivAt expNegInvGlue ((x⁻¹)^2 * expNegInvGlue x) x := by
  simpa using expNegInvGlue.hasDerivAt_polynomial_eval_inv_mul 1 x

theorem ramp_deriv_nonneg (x : ℝ) : 0 ≤ deriv smoothTransition x := by
  have h := (glue_deriv (1-x)).comp x ((hasDerivAt_id' x).const_sub 1)
  have e := (glue_deriv x).div ((glue_deriv x).add h) (smoothTransition.pos_denom x).ne'
  change 0 ≤ deriv (fun z => expNegInvGlue z / (expNegInvGlue z + expNegInvGlue (1-z))) x
  erw [e.deriv]
  refine div_nonneg ?_ (sq_nonneg _)
  have h1 := mul_nonneg (mul_nonneg (sq_nonneg x⁻¹) (expNegInvGlue.nonneg x))
    (expNegInvGlue.nonneg (1-x))
  have h2 := mul_nonneg (mul_nonneg (sq_nonneg (1-x)⁻¹) (expNegInvGlue.nonneg (1-x)))
    (expNegInvGlue.nonneg x)
  simp only [Pi.add_apply,Function.comp_apply]
  nlinarith only [h1,h2]

theorem ramp_deriv_bound :
    ∃ D : ℝ, 0 < D ∧ ∀ x, deriv smoothTransition x ≤ D := by
  have hs : ContDiff ℝ ∞ smoothTransition := smoothTransition.contDiff
  obtain ⟨D,hD⟩ := (isCompact_Icc (a := (0:ℝ)) (b := 1)).image
    (hs.continuous_deriv (by simp)) |>.bddAbove
  refine ⟨max 1 D,zero_lt_one.trans_le (le_max_left _ _),fun x => ?_⟩
  by_cases hl : x < 0
  · have e : smoothTransition =ᶠ[𝓝 x] fun _ => 0 := by
      filter_upwards [Iio_mem_nhds hl] with y hy
      exact smoothTransition.zero_of_nonpos (le_of_lt hy)
    rw [e.deriv_eq,deriv_const]
    exact zero_le_one.trans (le_max_left ..)
  by_cases hu : 1 < x
  · have e : smoothTransition =ᶠ[𝓝 x] fun _ => 1 := by
      filter_upwards [Ioi_mem_nhds hu] with y hy
      exact smoothTransition.one_of_one_le (le_of_lt hy)
    rw [e.deriv_eq,deriv_const]
    exact zero_le_one.trans (le_max_left ..)
  exact (hD ⟨x,⟨not_lt.mp hl,not_lt.mp hu⟩,rfl⟩).trans (le_max_right ..)

theorem slow_ramp {ε : ℝ} (he : 0 < ε) (s : ℝ) :
    ∃ (t : ℝ) (f : ℝ → ℝ), t < s ∧ ContDiff ℝ ∞ f ∧
      (∀ x, f x ∈ Icc (0:ℝ) 1) ∧ (∀ x, x ≤ t → f x = 0) ∧
      (∀ x, s ≤ x → f x = 1) ∧ (∀ x, deriv f x ∈ Icc (0:ℝ) ε) := by
  obtain ⟨D,hD,u⟩ := ramp_deriv_bound
  let l := D / ε
  have hl : 0 < l := div_pos hD he
  let t := s-l
  let f := fun x => smoothTransition ((x-t)/l)
  have hs : ContDiff ℝ ∞ smoothTransition := smoothTransition.contDiff
  refine ⟨t,f,sub_lt_self s hl,hs.comp (by fun_prop),
    fun x => ⟨smoothTransition.nonneg _,smoothTransition.le_one _⟩,
    fun x h => smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg
      (sub_nonpos.mpr h) hl.le),
    fun x h => smoothTransition.one_of_one_le ((one_le_div hl).mpr (by unfold t;linarith)),
    fun x => ?_⟩
  have e : HasDerivAt f (deriv smoothTransition ((x-t)/l) * (1/l)) x :=
    (hs.differentiable (by simp) _).hasDerivAt.comp x
      (((hasDerivAt_id' x).sub_const t).div_const _)
  rw [e.deriv,← mul_div_assoc,mul_one]
  exact ⟨div_nonneg (ramp_deriv_nonneg _) hl.le,(div_le_iff₀ hl).mpr
    ((u _).trans_eq (show D = ε*l by unfold l; rw [mul_div_cancel₀ _ he.ne']))⟩

#print axioms slow_ramp
end AbsoluteHodge.Bridge.Disk.Shore
