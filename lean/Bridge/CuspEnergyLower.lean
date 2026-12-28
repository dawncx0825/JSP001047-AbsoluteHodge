module
public import Bridge.CuspEnergyAmbient
import Mathlib.Tactic.Linarith

/-! The contraction of a bounded two-form is a bounded scalar. This
is the quantity entering the Kähler identity for a cutoff potential. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.Disk.Shore
open OAI.NumberTheory.Transcendence Analytic Kahler Module Ext
open scoped ComplexOrder ComplexConjugate
set_option maxHeartbeats 2200000
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E]
    [FiniteDimensional ℝ E] {m : ℕ} {ω : Ext E} {b : Basis (Fin m) ℝ E}
    (h : Positive ω) (hb : Paired b) {x : Ext E} {C : ℝ}

include h hb in
theorem double_contract_norm (dx : HasDeg x 2)
    (hx : density ω b x x ≤ (C:ℂ) * density ω b 1 1)
    {v : E} (hv : flat ω v v = 1) :
    ‖aug (contract (J v) (contract v x))‖ ≤ C + 1 := by
  let z := contract (J v) (contract v x)
  have dz : HasDeg z 0 := (dx.contract v).contract (J v)
  have hz : density ω b z z ≤ (C:ℂ) * density ω b 1 1 := by
    refine (density_contraction h hb (J v) (contract v x)).trans ?_
    rw [h.flat_J_J,hv,one_mul]
    refine (density_contraction h hb v x).trans ?_
    rw [hv,one_mul]
    exact hx
  have e := density_scalar_bound h hb dz hz
  change conj (aug z) * aug z ≤ (C:ℂ) at e
  rw [mul_comm,Complex.mul_conj,Complex.normSq_eq_norm_sq] at e
  have u : ‖aug z‖^2 ≤ C := e.1
  change ‖aug z‖ ≤ C + 1
  nlinarith [sq_nonneg (‖aug z‖ - 1),norm_nonneg (aug z)]

include h hb in
theorem density_lower_bound (dx : HasDeg x 2)
    (hx : density ω b x x ≤ (C:ℂ) * density ω b 1 1) :
    ‖aug (lower ω x)‖ ≤ (finrank ℝ E : ℝ) * (C + 1) := by
  rw [lower_def,map_smul,map_sum,smul_eq_mul,norm_mul]
  refine (mul_le_of_le_one_left (norm_nonneg _) ?_).trans ?_
  · rw [norm_inv]
    exact inv_le_one_of_one_le₀ (by norm_num)
  · refine (norm_sum_le _ _).trans ?_
    refine (Finset.sum_le_sum (fun i _ =>
      double_contract_norm h hb dx hx (h.isFrame.one i))).trans_eq ?_
    rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]

#print axioms density_lower_bound
end AbsoluteHodge.Bridge.Disk.Shore
