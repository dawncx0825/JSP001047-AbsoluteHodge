module
public import Bridge.K1Probe

/-! Absorb the packet mass and the inverse sector radius in the ticket bound. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.K1

lemma ticket_bound {T L k X δ α β β₀ : ℝ}
    (hT : 0 < T) (hL : 0 < L) (hk : 1 ≤ k) (hδ : 0 < δ)
    (hβ : β₀ ≤ β) (hX : X ≤ L * δ * k ^ α / k ^ β) :
    T * (k / k ^ β) * X / δ ≤ T * L * k ^ (1 + α - 2 * β₀) := by
  have hk' : 0 < k := zero_lt_one.trans_le hk
  have hp := Real.rpow_pos_of_pos hk' β
  calc
    _ ≤ T * (k / k ^ β) * (L * δ * k ^ α / k ^ β) / δ := by
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hX (by positivity)) hδ.le
    _ = T * L * k ^ (1 + α - 2 * β) := by
      rw [Real.rpow_sub hk',Real.rpow_add hk',Real.rpow_one,two_mul,
        Real.rpow_add hk']
      field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hk (by linarith)) (mul_pos hT hL).le

lemma price_from_height {T L k X δ α β β₀ h : ℝ}
    (hT : 0 < T) (hL : 0 < L) (hk : 1 ≤ k) (hδ : 0 < δ)
    (hβ : β₀ ≤ β) (price : 1 + h + Real.log k ≤ δ * k ^ α)
    (hX : X ≤ L * (1 + h + Real.log k) / k ^ β) :
    T * (k / k ^ β) * X / δ ≤ T * L * k ^ (1 + α - 2 * β₀) := by
  apply ticket_bound hT hL hk hδ hβ
  rw [mul_assoc L δ]
  exact hX.trans (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left price hL.le)
    (Real.rpow_nonneg (zero_le_one.trans hk) _))

end AbsoluteHodge.Bridge.K1
