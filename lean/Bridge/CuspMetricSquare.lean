module
public import Bridge.CuspEnergyContraction
import Mathlib.Tactic.Ring

/-! The positive rank-one contribution of the cutoff Hessian. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.Disk.Shore
open OAI.NumberTheory.Transcendence Analytic Kahler Ext
open scoped ComplexOrder ComplexConjugate
set_option maxHeartbeats 2100000
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E]
    [FiniteDimensional ℝ E] {a : Ext E}

-- The alternating evaluation is the degree-two formula used in
-- upstream Geo/Kahler/Projective.lean, eval_product.
theorem wedge_eval (ha : a.HasDeg 1) (b : Ext E) (v w : E) :
    eval ![v,w] (a * b) =
      eval ![v] a * eval ![w] b - eval ![w] a * eval ![v] b := by
  obtain ⟨ℓ,rfl⟩ := ha.exists_ι
  rw [eval_ι_mul,eval_ι,eval_ι,Fin.sum_univ_two]
  have h (c : Fin 1 → E) : c = ![c 0] := by ext i; fin_cases i; rfl
  rw [h (fun j => ![v,w] ((0 : Fin 2).succAbove j)),
    h (fun j => ![v,w] ((1 : Fin 2).succAbove j))]
  simp [sub_eq_add_neg]

theorem square_identity (ha : a.HasDeg 1) (ra : bar a = a) (v : E) :
    (eval ![v,J v] (a * weil a)).re = -(‖eval ![v] a‖^2 + ‖eval ![J v] a‖^2) := by
  have q (w : E) : eval ![w] (weil a) = eval ![J w] a := by
    rw [weil_def,eval_pull]
    rw [show (fun i => J (![w] i)) = ![J w] by funext i;fin_cases i;rfl]
  have neg (w : E) : eval ![-w] a = -eval ![w] a := by
    obtain ⟨ℓ,rfl⟩ := ha.exists_ι
    simp
  have r (w : E) : (eval ![w] a * eval ![w] a).re = ‖eval ![w] a‖^2 := by
    have h : conj (eval ![w] a) = eval ![w] a := by rw [← eval_bar,ra]
    nth_rw 2 [← h]
    rw [Complex.mul_conj,Complex.ofReal_re,Complex.normSq_eq_norm_sq]
  rw [wedge_eval ha,q,q,J_J,neg,mul_neg,Complex.sub_re,Complex.neg_re,r,r]
  ring

theorem square_slope (ha : a.HasDeg 1) (ra : bar a = a) (v : E)
    {p ε : ℝ} (hp : 0 ≤ p) (hl : p ≤ ε) :
    let z := (p:ℂ) • a
    let d := -(eval ![v,J v] (z * weil a)).re
    0 ≤ d ∧ ‖eval ![v] z‖^2 ≤ ε * d := by
  dsimp only
  rw [smul_mul_assoc,map_smul,smul_eq_mul,Complex.re_ofReal_mul,square_identity ha ra,
    mul_neg,neg_neg,map_smul,smul_eq_mul,norm_mul,Complex.norm_real,Real.norm_of_nonneg hp,mul_pow]
  refine ⟨by positivity,?_⟩
  rw [sq p,← mul_assoc ε p]
  exact mul_le_mul (mul_le_mul_of_nonneg_right hl hp) (le_add_of_nonneg_right (sq_nonneg _))
    (sq_nonneg _) (mul_nonneg (hp.trans hl) hp)

#print axioms square_slope
end AbsoluteHodge.Bridge.Disk.Shore
