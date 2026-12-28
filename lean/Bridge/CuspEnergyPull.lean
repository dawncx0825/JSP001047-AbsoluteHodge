module
public import Bridge.CuspEnergyContraction
import all OAI.NumberTheory.Transcendence.Geo.Kahler.TangentStar

/-! Uniform control of pullback densities for the induced metric,
independent of the map and its higher derivatives. A dimension factor
suffices, so no adapted frames in a family are needed. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.Disk.Shore
open OAI.NumberTheory.Transcendence Analytic Kahler Module Ext
open scoped ComplexOrder ComplexConjugate
set_option maxHeartbeats 2500000
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace ℂ F]
    [FiniteDimensional ℝ F] {m n : ℕ} {ω : Ext E} {τ : Ext F}
    {b : Basis (Fin m) ℝ E} {w : Basis (Fin n) ℝ F}
    (h : Positive ω) (hb : Paired b) (p : Positive τ) (hw : Paired w)

include h hb in
theorem density_frame {x : Ext E} {k : ℕ} (hx : HasDeg x k)
    {u : Fin (finrank ℝ E) → E} (hu : IsFrame ω u) :
    (k : ℂ) * density ω b x x =
      ∑ j, density ω b (contract (u j) x) (contract (u j) x) := by
  have he := hu.euler h hx
  have he' : (k:ℂ) * density ω b x x = density ω b (((k:ℤ):ℂ) • x) x := by simp
  rw [he',← he,map_sum,LinearMap.sum_apply]
  simp only [density_ι_mul h]

include p hw in
theorem density_scalar_bound {x : Ext F} (hx : HasDeg x 0) {c : ℂ}
    (hc : density τ w x x ≤ c * density τ w 1 1) :
    star (aug x) * aug x ≤ c := by
  have e : density τ w x x = (star (aug x) * aug x) * density τ w 1 1 := by
    conv_lhs => rw [← hx.algebraMap_aug,Algebra.algebraMap_eq_smul_one,
      map_smulₛₗ (density τ w),LinearMap.smul_apply,map_smul,smul_smul,smul_eq_mul]
    rfl
  rw [e] at hc
  have lp := density_one_pos p (p.eval_pow_pos w hw)
  have h' := mul_le_mul_of_nonneg_right hc (inv_nonneg.mpr lp.le)
  simpa only [mul_assoc,mul_inv_cancel₀ lp.ne',mul_one] using h'

include h hb p hw in
theorem density_pull_bound (f : E →L[ℝ] F) (hf : ∀ v, flat τ (f v) (f v) ≤ flat ω v v)
    {x : Ext F} {k : ℕ} (hx : HasDeg x k) {c : ℂ} (hc : density τ w x x ≤ c * density τ w 1 1) :
    density ω b (pull f x) (pull f x) ≤
      ((finrank ℝ E : ℂ) ^ k * c) * density ω b 1 1 := by
  induction k generalizing x with
  | zero =>
    have hd : HasDeg x 0 := hx
    have H := density_scalar_bound p hw hd hc
    have e : pull f x = aug x • (1 : Ext E) := by
      conv_lhs => rw [← hd.algebraMap_aug,Algebra.algebraMap_eq_smul_one,map_smul,map_one]
    rw [e,map_smulₛₗ (density ω b),LinearMap.smul_apply,map_smul,smul_smul,smul_eq_mul,
      pow_zero,one_mul]
    exact mul_le_mul_of_nonneg_right H (density_nonneg h hb _)
  | succ k ih =>
    obtain ⟨u,hu⟩ := h.exists_frame
    have hd (v : F) : HasDeg (contract v x) k := by simpa using hx.contract v
    have hk : (1:ℂ) ≤ k.succ := by exact_mod_cast (Nat.succ_pos k)
    apply (le_mul_of_one_le_left (density_nonneg h hb (pull f x)) hk).trans
    rw [density_frame h hb (hx.pull f) hu]
    have bound (j : Fin (finrank ℝ E)) :
        density ω b (contract (u j) (pull f x)) (contract (u j) (pull f x)) ≤
          ((finrank ℝ E : ℂ) ^ k * c) * density ω b 1 1 := by
      rw [contract_pull]
      apply ih (hd _)
      refine (density_contraction p hw _ _).trans (le_trans ?_ hc)
      exact mul_le_of_le_one_left (density_nonneg p hw _) ((hf _).trans_eq (hu.one j))
    refine (Finset.sum_le_sum (s := Finset.univ) (fun j _ => bound j)).trans_eq ?_
    rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,pow_succ']
    simp only [mul_assoc]

#print axioms density_pull_bound
end AbsoluteHodge.Bridge.Disk.Shore
