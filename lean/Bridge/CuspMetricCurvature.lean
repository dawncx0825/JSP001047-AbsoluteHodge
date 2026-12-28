module
public import Bridge.CuspEnergyLower
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! Absorb a smooth curvature term into a fixed multiple of the
original Kähler form on all fibers. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.Disk.Shore
open OAI.NumberTheory.Transcendence Analytic Kahler Module Ext
open scoped ComplexOrder ComplexConjugate
set_option maxHeartbeats 2400000
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E]
    [FiniteDimensional ℝ E] {m : ℕ} {ω : Ext E} {b : Basis (Fin m) ℝ E}
    {x : Ext E} {C : ℝ}

theorem flat_nonneg (h : Positive ω) (v : E) : 0 ≤ flat ω v v := by
  by_cases hv : v = 0
  · simp [hv]
  · exact (h.flat_pos v hv).le

theorem flat_re (h : Positive ω) (v : E) :
    flat ω v v = ((flat ω v v).re : ℂ) := by
  exact Complex.ext rfl (flat_nonneg h v).2.symm

theorem curvature_bound (h : Positive ω) (hb : Paired b) (dx : HasDeg x 2)
    (hx : density ω b x x ≤ (C:ℂ) * density ω b 1 1)
    (hc : 0 ≤ C) (v : E) :
    ‖eval ![v,J v] x‖ ≤ (C + 1) * (flat ω v v).re := by
  let z := contract (J v) (contract v x)
  have dz : HasDeg z 0 := (dx.contract v).contract (J v)
  have p := flat_nonneg h v
  have hz : density ω b z z ≤
      (flat ω v v * (flat ω v v * C)) * density ω b 1 1 := by
    refine (density_contraction h hb (J v) (contract v x)).trans ?_
    rw [h.flat_J_J,mul_assoc,mul_assoc]
    exact mul_le_mul_of_nonneg_left ((density_contraction h hb v x).trans
      (mul_le_mul_of_nonneg_left hx p)) p
  have e := density_scalar_bound h hb dz hz
  change conj (aug z) * aug z ≤ _ at e
  rw [mul_comm (conj _),Complex.mul_conj,Complex.normSq_eq_norm_sq,flat_re h v,
    ← Complex.ofReal_mul,← Complex.ofReal_mul] at e
  have e' : ‖aug z‖^2 ≤ (flat ω v v).re * ((flat ω v v).re * C) := e.1
  have l : 0 ≤ (flat ω v v).re := p.1
  rw [eval_succ,eval_succ,eval_zero]
  change ‖aug z‖ ≤ _
  apply le_of_pow_le_pow_left₀ (by decide : (2:ℕ) ≠ 0) (by positivity)
  apply e'.trans
  rw [mul_pow,show (flat ω v v).re * ((flat ω v v).re * C) = C * (flat ω v v).re^2 by ring]
  exact mul_le_mul_of_nonneg_right (by nlinarith) (sq_nonneg _)

#print axioms curvature_bound
end AbsoluteHodge.Bridge.Disk.Shore
