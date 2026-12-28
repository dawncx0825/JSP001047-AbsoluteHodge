module
public import Bridge.ScreenPPChartSeed
import OAI.NumberTheory.Transcendence.PeriodBounds.FlagInterpolation.ConjugateFlags
import OAI.NumberTheory.Transcendence.IteratedPeriods.PolarizedTensorFrames
import OAI.NumberTheory.Transcendence.PeriodBounds.FlagInterpolation.FrameChoices
import OAI.NumberTheory.Transcendence.PeriodBounds.FlagInterpolation.UltraproductFlags

/-! Control both the frame and its inverse from one-sided column bounds. The rescaled determinant has fixed nonzero norm by polarization and zero total weight. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.PP
open OAI.NumberTheory.Transcendence PeriodBounds Schanuel.MovingFlags
open Matrix Filter LimitStates FlagInterpolation Topology IteratedPeriods
open scoped Matrix.Norms.Elementwise

variable {I : Type} [Fintype I] [DecidableEq I] {S : Scale ℕ}
    {k : LogScale S.U} {wt : I → ℤ} {B : MumfordTate.Spec.Pairing I}

lemma det_realD (h : ∑ i, wt i = 0) (r : ℝ) : (realD r wt).det = 1 := by
  rw [realD,det_diagonal,← Complex.ofReal_prod,← Real.exp_sum,← Finset.sum_mul,
    ← Finset.sum_div,Finset.sum_neg_distrib,← Int.cast_sum,h]
  simp

lemma frame_det {F : MumfordTate.Spec.Filtration I} {d g}
    (hf : PolarizedFlagFrame B F d g) : ‖g⁻¹.det‖ ^ 2 = ‖B.Q.det‖ := by
  have e := congrArg (fun M : Matrix I I ℂ => ‖M.det‖) hf.diag
  simp only [det_mul,det_conjTranspose,norm_mul,norm_star,standardPairingMatrix,
    det_diagonal,norm_prod,norm_zpow,norm_neg,norm_one,_root_.one_zpow,Finset.prod_const_one] at e
  rw [det_nonsing_inv,Ring.inverse_eq_inv,norm_inv,inv_pow]
  apply inv_eq_of_mul_eq_one_right
  linarith [show ‖g.det‖ * ‖B.Q.det‖ * ‖g.det‖ = 1 from e]

lemma clear_of_det {A : ℕ → Matrix I I ℂ} (c : ℝ) (hc : 0 < c)
    (h : ∀ᶠ i in S.U, ‖(A i).det‖ ^ 2 = c)
    (K : I → I → ℝ) (hk : ∀ i j, ∀ᶠ n in S.U, ‖A n i j‖ ≤ K i j) :
    Clear k (matrixGerm S.U A) := by
  have aux (i j) : ∃ a : ℂ, Tendsto (fun n => A n i j) S.U (𝓝 a) := by
    obtain ⟨x,_,hx⟩ := (isCompact_closedBall 0 (K i j)).ultrafilter_le_nhds'
      (S.U.map (fun n => A n i j)) (show ∀ᶠ n in S.U, A n i j ∈ Metric.closedBall 0 (K i j) from by
        simpa using hk i j)
    exact ⟨x,hx⟩
  choose M hM using aux
  let m : Matrix I I ℂ := Matrix.of M
  have hm : Tendsto A S.U (𝓝 m) :=
    tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr (hM i)
  have lim : Tendsto (fun n => ‖(A n).det‖ ^ 2) S.U (𝓝 (‖m.det‖ ^ 2)) :=
    ((continuous_id.matrix_det.tendsto m).comp hm).norm.pow _
  have e := tendsto_nhds_unique lim (tendsto_const_nhds.congr' (EventuallyEq.symm h))
  have ne : m.det ≠ 0 := by intro z; rw [z,norm_zero,zero_pow (by decide)] at e; exact hc.ne e
  have inv : Tendsto (fun n => (A n)⁻¹) S.U (𝓝 m⁻¹) :=
    (continuousAt_matrix_inv m (by rw [show Ring.inverse = (Inv.inv : ℂ → ℂ) from funext Ring.inverse_eq_inv]; exact continuousAt_inv₀ ne)).tendsto.comp hm
  refine ⟨isUnit_flicker.mpr ?_,fun i j => k.log.sub_of_bounded (K i j) (hk i j),?_⟩
  · filter_upwards [h] with n hn
    rw [isUnit_iff_isUnit_det,isUnit_iff_ne_zero]
    intro hn'
    simp [hn'] at hn
    exact hc.ne hn
  · rw [← flicker_inv]
    intro i j
    have li : Tendsto (fun n => (A n)⁻¹ i j) S.U (𝓝 (m⁻¹ i j)) :=
      ((continuous_id.matrix_elem i j).tendsto _).comp inv
    exact k.log.sub_of_bounded (‖m⁻¹ i j‖ + 1) ((li.norm.eventually
      (gt_mem_nhds (lt_add_one _))).mono fun _ h => h.le)

lemma tempered_of_column_bound {F : ℕ → Tape ℂ I} (h : ∑ i, wt i = 0)
    (cols : ∀ j, ∃ C : ℝ, ∀ᶠ n in S.U, ∀ d g,
      PolarizedFlagFrame B (F n) d g → ∀ i,
      ‖g⁻¹ i j‖ * (k.height n) ^ (-(wt j : ℝ) / 2) ≤ C) :
    Tempered (S := S) k wt (fun _ => B) F := by
  intro d g hf
  choose C hC using cols
  let A (n : ℕ) := (g n)⁻¹ * realD (k.height n) wt
  have bd (i j : I) : ∀ᶠ n in S.U, ‖A n i j‖ ≤ C j := by
    filter_upwards [hf,hC j,k.grows.eventually (eventually_gt_atTop 0)] with n hn cn kn
    unfold A realD
    rw [mul_diagonal,norm_mul,Complex.norm_real,Real.norm_of_nonneg (Real.exp_pos _).le,
      mul_comm _ (Real.log _),← Real.rpow_def_of_pos kn]
    exact cn _ _ hn i
  have det : ∀ᶠ n in S.U, ‖(A n).det‖ ^ 2 = ‖B.Q.det‖ := by
    filter_upwards [hf] with n hn
    unfold A; rw [det_mul,det_realD h,mul_one,frame_det hn]
  have clear : Clear k ((matrixGerm S.U g)⁻¹ * tilt k wt) := by
    rw [← flicker_inv,tilt,← matrixGerm_mul]
    exact clear_of_det _ (norm_pos_iff.mpr ((isUnit_iff_isUnit_det _).mp B.isUnit).ne_zero)
      det (fun _ j => C j) bd
  have unit := isUnit_flicker.mpr (hf.mono fun _ h => h.isUnit)
  refine ⟨unit,?_,clear.small⟩
  have a := clear.rev
  rw [Matrix.mul_inv_rev,nonsing_inv_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp unit)] at a
  exact a

end AbsoluteHodge.Bridge.PP
