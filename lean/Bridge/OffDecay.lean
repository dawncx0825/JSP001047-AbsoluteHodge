module
public import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.Puiseux.Setting
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Linarith

/-! Exponential smallness of the actual ramified parameter. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.Affine.Pencil.Off
open Filter Topology Asymptotics
open OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.Puiseux
set_option maxHeartbeats 850000

def clock (r : ℕ) (y : ℝ) : ℂ := q (Complex.I * y) ^ r

theorem clock_zero {r : ℕ} (hr : r ≠ 0) : Tendsto (clock r) atTop (𝓝 0) := by
  have h : Tendsto (fun y : ℝ => q (Complex.I * y)) atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    simp only [norm_q,Complex.mul_im,Complex.I_re,zero_mul,Complex.I_im,one_mul,
      Complex.ofReal_re,zero_add]
    exact Real.tendsto_exp_atBot.comp
      (tendsto_id.const_mul_atTop_of_neg (by have := Real.pi_pos; linarith))
  change Tendsto (fun y : ℝ => q (Complex.I * y)^r) atTop (𝓝 0)
  simpa only [zero_pow hr] using h.pow r

theorem clock_decay {r : ℕ} (hr : r ≠ 0) (k : ℤ) {C : ℝ} (pc : 0 < C) :
    ∀ᶠ y : ℝ in atTop, ‖clock r y‖ * C ≤ y ^ k := by
  have h := (isLittleO_exp_neg_mul_rpow_atTop
    (show 0 < 2 * Real.pi by positivity) (k:ℝ)).def (inv_pos.mpr pc)
  filter_upwards [h,eventually_gt_atTop (0:ℝ)] with y hy py
  simp only [Real.norm_of_nonneg (Real.exp_pos _).le,Real.rpow_intCast,
    Real.norm_of_nonneg (show 0 ≤ y ^ k by positivity),neg_mul] at hy
  have p : Real.exp (-2 * Real.pi * y) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by nlinarith [mul_pos Real.pi_pos py])
  rw [clock,norm_pow,norm_q]
  simp only [Complex.mul_im,Complex.I_re,zero_mul,Complex.I_im,one_mul,
    Complex.ofReal_re,zero_add]
  rw [← le_div_iff₀ pc,div_eq_inv_mul]
  exact (pow_le_of_le_one (Real.exp_pos _).le p hr).trans (by simpa [neg_mul] using hy)

theorem zzero (k : ℤ) (hk : k < 0) :
    Tendsto (fun y : ℝ => y ^ k) atTop (𝓝 0) := by
  simpa [Real.rpow_intCast] using tendsto_rpow_neg_atTop
    (show (0:ℝ) < -(k:ℝ) by exact neg_pos.mpr (by exact_mod_cast hk))

#print axioms clock_zero
#print axioms clock_decay
#print axioms zzero
end AbsoluteHodge.Bridge.Affine.Pencil.Off
