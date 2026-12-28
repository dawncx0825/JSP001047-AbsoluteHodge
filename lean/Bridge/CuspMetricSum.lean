module
public import Bridge.CuspEnergyContraction
import Mathlib.Tactic.Ring

/-! Uniform bounds for scalar coefficients and finite sums of forms. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.Disk.Shore
open OAI.NumberTheory.Transcendence Analytic Kahler Ext Module
open scoped ComplexOrder ComplexConjugate
set_option maxHeartbeats 2300000
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E]
    [FiniteDimensional ℝ E] {m : ℕ} {ω : Ext E} {b : Basis (Fin m) ℝ E}
    (h : Positive ω) (hb : Paired b)

include h hb

theorem density_coeff {c : ℂ} (hc : ‖c‖ ≤ 1) (x : Ext E) :
    density ω b (c • x) (c • x) ≤ density ω b x x := by
  rw [map_smul,LinearMap.map_smulₛₗ,LinearMap.smul_apply,smul_eq_mul,smul_eq_mul,← mul_assoc]
  apply mul_le_of_le_one_left (density_nonneg h hb x)
  change c * conj c ≤ 1
  rw [Complex.mul_conj,Complex.normSq_eq_norm_sq]
  exact_mod_cast pow_le_one₀ (norm_nonneg c) hc (n := 2)

theorem density_pair (x y : Ext E) :
    density ω b (x+y) (x+y) ≤ 2 * (density ω b x x + density ω b y y) := by
  have p := density_nonneg h hb (x-y)
  apply le_of_sub_nonneg
  convert p using 1
  simp only [map_add,map_sub,LinearMap.add_apply,LinearMap.sub_apply]
  ring

theorem density_total {J : Type*} (s : Finset J) (x : J → Ext E) (A : J → ℝ)
    {c : ℂ} (hc : 0 ≤ c) (ha : ∀ j ∈ s, 0 ≤ A j)
    (hx : ∀ j ∈ s, density ω b (x j) (x j) ≤ (A j:ℂ) * c) :
    density ω b (∑ j ∈ s, x j) (∑ j ∈ s, x j) ≤
      ((2:ℂ)^s.card * (∑ j ∈ s, (A j:ℂ))) * c := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert j s hj ih =>
    have q := ih (fun i hi => ha i (Finset.mem_insert_of_mem hi))
      (fun i hi => hx i (Finset.mem_insert_of_mem hi))
    have hA : 0 ≤ (A j:ℂ) * c := mul_nonneg
      (by exact_mod_cast ha j (Finset.mem_insert_self j s)) hc
    have h2 : 1 ≤ (2:ℂ)^s.card := one_le_pow₀ (by norm_num)
    rw [Finset.sum_insert hj,Finset.sum_insert hj,Finset.card_insert_of_notMem hj]
    apply (density_pair h hb _ _).trans
    apply le_trans (mul_le_mul_of_nonneg_left
      (add_le_add ((hx j (Finset.mem_insert_self j s)).trans
        (le_mul_of_one_le_left hA h2)) q) (by norm_num : 0 ≤ (2:ℂ)))
    exact le_of_eq (by ring)

#print axioms density_coeff
#print axioms density_total
end AbsoluteHodge.Bridge.Disk.Shore
