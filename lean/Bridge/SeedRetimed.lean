module
public import OAI.NumberTheory.Transcendence.PeriodBounds.ReturnBounds.ScaleDecimation
public import OAI.NumberTheory.Transcendence.PeriodBounds.ReturnBounds.ScaleArithmetic

/-! Rounding the reduced scale preserves every subpower bound and
turns a faint approximation into exponential accuracy for every constant. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge
open Filter Real OAI.NumberTheory.Transcendence.PeriodBounds.ReturnBounds

theorem scale_decimation : ScaleDecimationLaw := by
  intro K l hl
  let d := fun n => decimate (K.k n) l
  have lo (n) : K.k n ^ l ≤ d n := Nat.le_ceil _
  have hi (n) : d n ≤ 2 * K.k n ^ l := by
    have h := one_le_rpow (K.one_lt n).le hl.1.le
    exact (Nat.ceil_lt_add_one (rpow_nonneg (K.pos n).le l)).le.trans (by linarith)
  have ht (n) : 2 ≤ d n := by
    have h : 1 < (⌈K.k n ^ l⌉₊ : ℝ) :=
      lt_of_lt_of_le (one_lt_rpow (K.one_lt n) hl.1) (lo n)
    change (2:ℝ) ≤ (⌈K.k n ^ l⌉₊ : ℝ)
    have hh : 1 < ⌈K.k n ^ l⌉₊ := by exact_mod_cast h
    exact_mod_cast Nat.succ_le_of_lt hh
  let k : Stage := ⟨d,ht,tendsto_atTop_mono lo (K.k_rpow hl.1)⟩
  have control {C t : ℝ} (h : l < t) : ∀ᶠ n in atTop, C * k.k n < K.k n ^ t := by
    filter_upwards [K.mul_rpow h (|C| * 2)] with n hn
    refine lt_of_le_of_lt ?_ hn
    rw [mul_assoc]
    exact mul_le_mul (le_abs_self _) (hi n) (k.pos n).le (abs_nonneg _)
  refine ⟨k,fun _ => rfl,?_,?_,?_,?_⟩
  · intro f
    constructor
    · intro hf ε hε
      filter_upwards [hf ε hε,control (C := 1) hl.2] with n hn hu
      rw [one_mul,rpow_one] at hu
      exact hn.trans (rpow_le_rpow (k.pos n).le hu.le hε.le)
    · intro hf ε hε
      filter_upwards [hf _ (mul_pos hl.1 hε)] with n hn
      rw [rpow_mul (K.pos n).le] at hn
      exact hn.trans (rpow_le_rpow (rpow_nonneg (K.pos n).le _) (lo n) hε.le)
  · intro t ht'
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    filter_upwards [K.mul_rpow ht' ε⁻¹] with n hn
    rw [Real.dist_eq,sub_zero,abs_of_pos (div_pos (rpow_pos_of_pos (K.pos _) _) (k.pos _)),
      div_lt_iff₀ (k.pos _)]
    exact (inv_mul_lt_iff₀ hε).mp (hn.trans_le (lo n))
  · apply tendsto_atTop.mpr
    intro C
    filter_upwards [control (C := C) hl.2] with n hn
    rw [rpow_one] at hn
    exact (le_div_iff₀ (k.pos _)).mpr hn.le
  · intro f hf C
    obtain ⟨t,hlt,hto⟩ := exists_between hl.2
    filter_upwards [hf.lt hto,control (C := C) hlt] with n hn hu
    exact hn.le.trans (exp_le_exp.mpr (neg_le_neg hu.le))

end AbsoluteHodge.Bridge
