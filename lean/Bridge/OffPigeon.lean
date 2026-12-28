module
public import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.Linarith

/-! One exponentially small factor. The deliberately enlarged denominator
also works for an empty product, whose premise is impossible. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.Affine.Pencil.Off

theorem small_factor {I : Type} [Fintype I] (f : I → ℝ)
    {a y : ℝ} (pc : 0 < a) (py : 0 < y)
    (h : ∏ i, f i ≤ Real.exp (-a*y)) :
    ∃ i, f i ≤ Real.exp (-(a / ((Fintype.card I:ℝ) + 1))*y) := by
  by_contra! bad
  let b := a / ((Fintype.card I:ℝ)+1)
  have pb : 0 < b := by unfold b; positivity
  have eq : b * ((Fintype.card I:ℝ)+1) = a := div_mul_cancel₀ _ (by positivity)
  have q : (Fintype.card I:ℝ) * b < a := by nlinarith
  have le : (∏ _ : I, Real.exp (-b*y)) ≤ ∏ i, f i :=
    Finset.prod_le_prod₀ (fun i _ => (Real.exp_pos _).le) (fun i _ => (bad i).le)
  rw [Finset.prod_const,Finset.card_univ,← Real.exp_nat_mul] at le
  exact (not_lt_of_ge (le.trans h)) (Real.exp_lt_exp.mpr (by
    nlinarith [mul_lt_mul_of_pos_right q py]))

#print axioms small_factor
end AbsoluteHodge.Bridge.Affine.Pencil.Off
