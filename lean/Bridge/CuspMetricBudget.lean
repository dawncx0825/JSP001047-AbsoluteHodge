module
public import Bridge.CuspMetricCurvature
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A single small change of Kähler metric absorbs all the cutoff
differentials, without losing control of fixed smooth forms. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.Disk.Shore
open OAI.NumberTheory.Transcendence Analytic Kahler
open scoped ComplexOrder
set_option maxHeartbeats 2100000
variable {I : Type*} [Fintype I]
def allowance (D : I → ℝ) : ℝ := 2 * ((∑ i, D i) + 1)
variable {D : I → ℝ} (hD : ∀ i, 0 ≤ D i)
include hD

theorem allowance_pos : 0 < allowance D := by
  have hs := Finset.sum_nonneg (s := Finset.univ) (fun i _ => hD i)
  unfold allowance
  positivity

theorem absorb_budget {b : I → ℝ} {a : ℝ} (ha : 0 ≤ a) (h : ∀ i, 0 ≤ D i * a - b i) :
    let r := a - (allowance D)⁻¹ * ∑ i, b i
    (2:ℝ)⁻¹ * a ≤ r ∧ ∀ i, D i * a - b i ≤ allowance D * r := by
  have hp := allowance_pos hD
  have hs : 0 ≤ ∑ i, D i := Finset.sum_nonneg (fun i _ => hD i)
  have ht : 0 ≤ ∑ i, (D i * a - b i) := Finset.sum_nonneg fun i _ => h i
  dsimp only
  constructor
  · apply le_of_mul_le_mul_left _ hp
    rw [mul_sub,← mul_assoc _ _ (∑ i, b i),mul_inv_cancel₀ hp.ne',one_mul]
    rw [Finset.sum_sub_distrib,← Finset.sum_mul] at ht
    unfold allowance
    linarith
  intro i
  have q := Finset.single_le_sum (f := fun j => D j * a - b j)
    (fun j _ => h j) (Finset.mem_univ i)
  rw [Finset.sum_sub_distrib,← Finset.sum_mul] at q
  rw [mul_sub,← mul_assoc _ _ (∑ i, b i),mul_inv_cancel₀ hp.ne',one_mul]
  unfold allowance
  linarith [mul_nonneg hs ha]

#print axioms absorb_budget
end AbsoluteHodge.Bridge.Disk.Shore
