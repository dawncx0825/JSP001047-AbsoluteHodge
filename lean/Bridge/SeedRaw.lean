module
public import Bridge.SeedRetimed
public import OAI.NumberTheory.Transcendence.PeriodBounds.ReturnBounds.ReturnCosts

/-! Absorb subpower prices after decimation, uniformly in the mass of a
prescribed packet and the degree of the chosen cover. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge
open Real Filter OAI.NumberTheory.Transcendence.PeriodBounds.ReturnBounds

theorem little_log (K : Stage) : K.Little (fun n => log (K.k n)) := by
  intro t ht
  filter_upwards [K.grows.eventually ((isLittleO_log_rpow_atTop ht).bound zero_lt_one)]
    with n hn
  simpa only [one_mul, Real.norm_of_nonneg (rpow_pos_of_pos (K.pos n) t).le] using hn

theorem price_fine {B K k η α ρ h δ : ℝ} {d : ℕ} (hK : 0 < K)
    (hk : 1 ≤ k) (hr : 0 < ρ) (hB : 0 ≤ B) (hd : 0 < δ)
    (cap : 4 * (B + log k) * B * K^(1-η) ≤ k^α)
    (hc : RawCost B (K^(1-η) * ρ) (ρ/4) d h δ) : FineCost k α d h δ := by
  have hl := log_nonneg hk
  have hp := rpow_pos_of_pos hK (1-η)
  have hh : 1 + h + log k ≤ (B + log k) * (K^(1-η)*ρ) := by
    rw [add_mul]
    exact add_le_add hc.height (le_mul_of_one_le_right hl hc.price)
  unfold FineCost
  calc
    _ = (1 + h + log k) * (1 / δ) := by ring
    _ ≤ ((B + log k) * (K^(1-η)*ρ)) * (d * (B * (ρ/4)⁻¹)) :=
      mul_le_mul hh hc.mass (by positivity) (by positivity)
    _ = d * (4 * (B + log k) * B * K^(1-η)) := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left cap (by positivity)

theorem price_eventually {K k : Stage} {l η α : ℝ} (ht : Retimed K k l)
    (hl : 0 < l) (he : η < 1) (ha : (1 - η)/l < α)
    {B : ℕ → ℝ} (hb : K.Little B) :
    ∀ᶠ n in atTop, ∀ ρ h δ : ℝ, ∀ d : ℕ, 0 < ρ → 0 ≤ B n → 0 < δ →
      RawCost (B n) (K.k n^(1-η) * ρ) (ρ/4) d h δ → FineCost (k.k n) α d h δ := by
  have ht' := (ht.stable _).mp (little_log k)
  have hx := ((K.little_const (4:ℝ)).mul (hb.add ht')).mul hb
  have ha' : 1 - η < l * α := by rw [mul_comm]; exact (div_lt_iff₀ hl).mp ha
  filter_upwards [hx _ (sub_pos.mpr ha')] with n hn
  intro ρ h δ d hr hB hd
  apply price_fine (K.pos n) (k.one_lt n).le hr hB hd
  rw [Real.rpow_sub (K.pos n)] at hn
  have h1 := (le_div_iff₀ (Real.rpow_pos_of_pos (K.pos n) _)).mp
    ((le_abs_self _).trans (show |4 * (B n + log (k.k n)) * B n| ≤ _ from hn))
  refine h1.trans ?_
  rw [rpow_mul (K.pos n).le,ht.eq]
  exact rpow_le_rpow (rpow_pos_of_pos (K.pos n) _).le (Nat.le_ceil _)
    ((div_pos (sub_pos.mpr he) hl).trans ha).le

end AbsoluteHodge.Bridge

