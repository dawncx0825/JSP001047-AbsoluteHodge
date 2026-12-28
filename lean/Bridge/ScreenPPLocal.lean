module
public import Bridge.ScreenPPCamera
import all OAI.NumberTheory.Transcendence.MumfordTate.Spec.VChart
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.SpecialFunctions.Exponential

/-! Local analytic normalization of a polarized flag with uniform control of the section, inverse and first differential. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.PP
open OAI.NumberTheory.Transcendence
open MumfordTate.Spec MumfordTate.Spec.Pairing Matrix Filter Topology Metric OAI.Analysis
open scoped Matrix.Norms.Frobenius ContDiff

variable {n : Type} [DecidableEq n] [Fintype n]
  {p : n → ℤ} {B : Pairing n} {F : Filtration n}

-- Adapted from OpenAI/math, IteratedPeriods/PolarizedDiskJetEstimates.lean.
-- The analytic inverse is needed to control the section on an open set.
lemma analytic_isometry (hf : B.Positive F) :
    ∃ σ, σ 1 = 1 ∧ ContDiffAt ℝ ω σ 1 ∧ (∀ g, B.Isom (σ g)) ∧
      ∀ᶠ g in 𝓝 (1 : Mat n), push (σ g) F = push g F := by
  let t : Mat n →L[ℝ] Mat n := tilt F B
  let e := fun x => NormedSpace.exp (t x)
  let r := fun x => 1 + (x - t x)
  let f := e * r
  have e0 : e 0 = 1 := by simp [e]
  have r0 : r 0 = 1 := by simp [r]
  have f0 : f 0 = 1 := by simp [f, e0, r0]
  have de : HasFDerivAt e t 0 := by
    have d : HasFDerivAt NormedSpace.exp (1 : Mat n →L[ℝ] Mat n) (t 0) := by
      rw [map_zero]; exact hasFDerivAt_exp_zero
    exact d.comp _ t.hasFDerivAt
  have dr : HasFDerivAt r (1 - t) 0 :=
    (1 - t).hasFDerivAt.const_add 1
  have df : HasFDerivAt f ((ContinuousLinearEquiv.refl ℝ _).toContinuousLinearMap) 0 := by
    have d := de.mul' dr
    erw [e0, r0, MulOpposite.op_one, one_smul, one_smul] at d
    have d : HasFDerivAt f (1 - t + t) 0 := d
    rw [sub_add_cancel] at d
    exact d
  have ce : ContDiffAt ℝ ω e 0 :=
    (NormedSpace.exp_analytic _).contDiffAt.comp _ t.contDiff.contDiffAt
  have cf : ContDiffAt ℝ ω f 0 := ce.mul (by unfold r; fun_prop)
  let h := cf.localInverse df (by simp)
  have ch : ContDiffAt ℝ ω h (f 0) := cf.to_localInverse df _
  have h1 : h (f 0) = 0 := cf.localInverse_apply_image df _
  have fh : ∀ᶠ g in 𝓝 (f 0), f (h g) = g :=
    (cf.hasStrictFDerivAt' df (by simp)).eventually_right_inverse
  rw [f0] at ch h1 fh
  refine ⟨e ∘ h, by simp [h1, e0], ?_, fun g => (hf.skew_tilt _).exp, ?_⟩
  · exact ContDiffAt.comp _ (by rwa [h1]) ch
  have l : Tendsto h (𝓝 1) (𝓝 0) := h1 ▸ ch.continuousAt
  have lr : Tendsto (r ∘ h) (𝓝 1) (𝓝 1) := by
    simpa only [r0] using dr.continuousAt.tendsto.comp l
  filter_upwards [fh, lr.eventually (Units.isOpen.mem_nhds isUnit_one)] with g hg u
  have q : push (r (h g)) F = F := by
    refine push_eq_of_maps u (fun _ => le_rfl) fun i v hv => ?_
    unfold r
    rw [add_mulVec, one_mulVec]
    exact add_mem hv (hf.resid_tilt _ i v hv)
  calc
    _ = push (f (h g)) F := by rw [show f = e * r from rfl, Pi.mul_apply, push_mul, q]; rfl
    _ = _ := by rw [hg]

open IteratedPeriods MumfordTate.H.VHS
open PeriodBounds PeriodBounds.FlagInterpolation.TransverseCharts

set_option backward.isDefEq.respectTransparency false in
lemma local_polarized (p : n → ℤ) :
    ∃ (σ : Mat n → Mat n) (C r : ℝ), 0 < C ∧ 0 < r ∧ (∀ A, IsUnit (σ A)) ∧
      ∀ A, ‖A - 1‖ < r →
        ContDiffAt ℝ ∞ σ A ∧ ‖σ A‖ ≤ C ∧ ‖(σ A)⁻¹‖ ≤ C ∧ ‖fderiv ℝ σ A‖ ≤ C ∧
        PolarizedFlagFrame (standardPairing p) (push A (standardFiltration p)) p (σ A) := by
  have h := PolarizedFlagFrame.standardPairing_frame p
  obtain ⟨σ,e,s,u,m⟩ := analytic_isometry h.positive
  have inv : ContinuousAt (fun A : Mat n => A⁻¹) (σ 1) := by
    rw [e]
    apply continuousAt_matrix_inv
    rw [Ring.inverse_eq_inv',det_one]
    exact continuousAt_inv₀ one_ne_zero
  let C := ‖σ 1‖ + ‖(σ 1)⁻¹‖ + ‖fderiv ℝ σ 1‖ + 1
  have ev : ∀ᶠ A in 𝓝 1,
      ContDiffAt ℝ ∞ σ A ∧ ‖σ A‖ ≤ C ∧ ‖(σ A)⁻¹‖ ≤ C ∧ ‖fderiv ℝ σ A‖ ≤ C ∧
        PolarizedFlagFrame (standardPairing p) (push A (standardFiltration p)) p (σ A) := by
    have a : ‖σ 1‖ < C := by dsimp [C]; linarith [norm_nonneg ((σ 1)⁻¹),norm_nonneg (fderiv ℝ σ 1)]
    have b : ‖(σ 1)⁻¹‖ < C := by dsimp [C]; linarith [norm_nonneg (σ 1),norm_nonneg (fderiv ℝ σ 1)]
    have c : ‖fderiv ℝ σ 1‖ < C := by dsimp [C]; linarith [norm_nonneg (σ 1),norm_nonneg ((σ 1)⁻¹)]
    filter_upwards [s.eventually (by simp),s.continuousAt.norm (ge_mem_nhds a),
      (inv.comp s.continuousAt).norm (ge_mem_nhds b),
      (s.continuousAt_fderiv (by simp)).norm (ge_mem_nhds c),m] with A d aa bb cc ee
    exact ⟨d.of_le (by simp),aa,bb,cc,by simpa only [mul_one,ee] using h.move (u A)⟩
  obtain ⟨r,hr,sub⟩ := Metric.mem_nhds_iff.mp ev
  exact ⟨σ,C,r,by unfold C; positivity,hr,fun A => (u A).isUnit,
    fun _ ha => sub (mem_ball.mpr (by rw [dist_eq_norm]; exact ha))⟩

lemma choose_pairing (p : n → ℤ) {U : Mat n} (hu : IsUnit U) (eq : U⁻¹ = Uᴴ) :
    ∃ B, PolarizedFlagFrame B (push U (standardFiltration p)) p U := by
  let P := standardPairing p
  have herm : (U * P.Q * Uᴴ).IsHermitian := by
    rw [Matrix.IsHermitian,conjTranspose_mul,conjTranspose_mul,conjTranspose_conjTranspose,
      P.herm.eq,mul_assoc]
  have inv : IsUnit Uᴴ := eq ▸ mat_inv_unit hu
  let B : Pairing n := ⟨_,herm,(hu.mul P.isUnit).mul inv,P.L⟩
  refine ⟨B,hu,(PolarizedFlagFrame.standardPairing_frame p).step,rfl,?_⟩
  change Uᴴ * (U * P.Q * Uᴴ) * U = P.Q
  have e : Uᴴ * U = 1 := eq ▸ mat_inv_mul hu
  rw [← mul_assoc,← mul_assoc,e,one_mul,mul_assoc,e,mul_one]

lemma cauchy_unit {A : ℂ → Mat n}
    (h : ∀ w ∈ closedBall (0:ℂ) 2, AnalyticAt ℂ A w ∧ ‖A w - 1‖ ≤ 1)
    {z : ℂ} (hz : z ∈ closedBall (0:ℂ) 1) (v : ℂ) :
    ‖fderiv ℝ A z v‖ ≤ ‖v‖ := by
  have sub : closedBall z 1 ⊆ closedBall (0:ℂ) 2 := by
    intro w hw
    exact mem_closedBall.mpr ((dist_triangle w z 0).trans (by
      linarith [mem_closedBall.mp hw,mem_closedBall.mp hz]))
  have da : DifferentiableOn ℂ (fun w => A w - 1) (closedBall z 1) :=
    fun w hw => ((h w (sub hw)).1.differentiableAt.sub_const 1).differentiableWithinAt
  have b := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le one_pos
    (da.diffContOnCl_ball (Set.Subset.refl _)) (fun w hw => (h w (sub (sphere_subset_closedBall hw))).2)
  rw [deriv_sub_const,div_one] at b
  have dz := (h z (sub (mem_closedBall_self zero_le_one))).1.differentiableAt.hasDerivAt
  erw [(dz.hasFDerivAt.restrictScalars ℝ).fderiv]
  change ‖v • deriv A z‖ ≤ _
  rw [norm_smul]
  exact mul_le_of_le_one_right (norm_nonneg _) b

end AbsoluteHodge.Bridge.PP
