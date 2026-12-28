module
public import Bridge.ScreenPPCofactor
public import OAI.NumberTheory.Transcendence.MumfordTate.Spec.VDisc
import OAI.NumberTheory.Transcendence.IteratedPeriods.PolarizedTensorFrames

/-! Control the inverse frame column by the Hodge metric of the corresponding basis vector. Polynomial metric growth provides the required tempered frames. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.PP
open OAI.NumberTheory.Transcendence PeriodBounds Schanuel.MovingFlags
open Matrix Filter LimitStates FlagInterpolation Topology IteratedPeriods
open MumfordTate.Spec Asymptotics

variable {I : Type} [Fintype I] [DecidableEq I] {S : Scale ℕ}
    {k : LogScale S.U} {wt : I → ℤ} {B : Pairing I}

lemma frame_entry {F : Filtration I} {d g}
    (hf : PolarizedFlagFrame B F d g) (i j : I) :
    ‖g⁻¹ i j‖ ^ 2 ≤ B.lengthSq F (Pi.single j 1) := by
  let x := g⁻¹ *ᵥ Pi.single j (1 : ℂ)
  have eq : Pi.single j (1 : ℂ) = g *ᵥ x := by
    rw [show x = _ from rfl,mulVec_mulVec,mat_mul_inv hf.isUnit,one_mulVec]
  have e : star x ⬝ᵥ x = ((∑ k, ‖x k‖ ^ 2 : ℝ) : ℂ) := by
    simp only [dotProduct,Pi.star_apply,Complex.ofReal_sum,Complex.ofReal_pow]
    exact Finset.sum_congr rfl fun _ _ => Complex.conj_mul' _
  rw [eq,Pairing.lengthSq,adjoint_dot,mulVec_mulVec,mulVec_mulVec,hf.metric,one_mulVec,
    e,Complex.norm_real,Real.norm_of_nonneg (by positivity)]
  simpa only [x,mulVec_single_one,Matrix.col_apply] using
    (Finset.single_le_sum (f := fun k => ‖x k‖ ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ i))

lemma tempered_of_length {F : ℕ → Filtration I} (h : ∑ i, wt i = 0)
    (cols : ∀ j : I, (fun n => B.lengthSq (F n) (Pi.single j 1)) =O[S.U]
      (fun n => k.height n ^ (wt j : ℝ))) :
    Tempered (S := S) k wt (fun _ => B) F := by
  apply tempered_of_column_bound h
  intro j
  obtain ⟨C,hC,e⟩ := (cols j).exists_nonneg
  refine ⟨Real.sqrt C,?_⟩
  filter_upwards [e.bound,k.grows.eventually (eventually_gt_atTop 0)] with n hn kn d g hf i
  have l : 0 ≤ B.lengthSq (F n) (Pi.single j 1) := norm_nonneg _
  rw [Real.norm_of_nonneg l, Real.norm_of_nonneg (Real.rpow_nonneg kn.le _)] at hn
  apply Real.le_sqrt_of_sq_le
  rw [mul_pow,← Real.rpow_mul_natCast kn.le]
  calc
    _ ≤ (C * k.height n ^ (wt j : ℝ)) * k.height n ^ (-(wt j : ℝ) / 2 * ↑(2:ℕ)) :=
      mul_le_mul_of_nonneg_right ((frame_entry hf i j).trans hn) (by positivity)
    _ = C := by
      rw [mul_assoc,← Real.rpow_add kn]
      push_cast
      rw [show (wt j : ℝ) + -(wt j : ℝ) / 2 * 2 = 0 by ring, Real.rpow_zero,mul_one]

end AbsoluteHodge.Bridge.PP
