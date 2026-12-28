module
public import Bridge.RankSpan

/-! A quantitative variant of the saturation step of Fu, Absolute Hodge
classes and the Mumford–Tate conjecture, Prop. 4.4 (2612.01938v1).
Instead of estimating the rank, use one coordinate attaining the maximum
of a nonzero difference. No prior rationality of the orbit span is needed. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.RankTest
open Matrix Filter OAI.NumberTheory.Transcendence PeriodBounds.ArithmeticOrbits
local notation "F" => ℚ_[2]
variable {I : Type} [Fintype I] {X : Set (I → F)} {v : I → F} {a : I}

/-- The exact separation is controlled by the 2-primary part of the index. -/
theorem index_gap (hv : v ∈ X) (unit : ∀ x ∈ X, x a = 1)
    (small : ∀ x ∈ X, ∀ j, ‖x j - v j‖ < ‖(saturationIndex X : F)‖) :
    ∀ x ∈ X, x = v := by
  intro x hx
  by_contra bad
  let z := x - v
  have nz : z ≠ 0 := sub_ne_zero.mpr bad
  obtain ⟨j,_,maxj⟩ := Finset.exists_max_image Finset.univ (fun i => ‖z i‖)
    ⟨a,Finset.mem_univ _⟩
  have nj : z j ≠ 0 := by
    intro zero
    apply nz
    ext i
    have hi : ‖z i‖ ≤ ‖z j‖ := maxj i (Finset.mem_univ _)
    simpa [zero] using hi
  let y := (z j)⁻¹ • z
  have hy : y ∈ overSpan X := by
    constructor
    · exact (Submodule.span F X).smul_mem _
        ((Submodule.span F X).sub_mem (Submodule.subset_span hx) (Submodule.subset_span hv))
    · intro i
      change ‖(z j)⁻¹ * z i‖ ≤ 1
      rw [norm_mul,norm_inv,inv_mul_le_iff₀ (norm_pos_iff.mpr nj),mul_one]
      exact maxj i (Finset.mem_univ _)
  let d := saturationIndex X
  have hd : d • y ∈ Submodule.span ℤ_[2] X :=
    (innerSpan X).nsmul_relIndex_mem hy
  have pos : 0 < ‖(d : F)‖ := (norm_nonneg _).trans_lt (small v hv j)
  have control : ∀ w ∈ Submodule.span ℤ_[2] X, ‖w j - w a * v j‖ < ‖(d : F)‖ := by
    intro w hw
    induction hw using Submodule.span_induction with
    | mem t ht => simpa [unit t ht] using small t ht j
    | zero => simpa using pos
    | add s t _ _ h g =>
      simp only [Pi.add_apply,add_mul]
      rw [add_sub_add_comm]
      exact (Padic.nonarchimedean ..).trans_lt (max_lt h g)
    | smul r w _ h =>
      change ‖(r : F) * w j - (r : F) * w a * v j‖ < _
      rw [mul_assoc,← mul_sub,norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg _) r.property).trans_lt h
  have hj : y j = 1 := inv_mul_cancel₀ nj
  have ha : y a = 0 := by simp [y,z,unit x hx,unit v hv]
  have hm := control _ hd
  rw [← Nat.cast_smul_eq_nsmul F] at hm
  simp [hj,ha] at hm

theorem norm_lower {d : ℕ} (hd : 0 < d) : (d : ℝ)⁻¹ ≤ ‖(d : F)‖ := by
  rw [Padic.norm_eq_zpow_neg_valuation (Nat.cast_ne_zero.mpr hd.ne'),
      Padic.valuation_natCast,zpow_neg,zpow_natCast]
  rw [← one_div, ← one_div]
  apply one_div_le_one_div_of_le (by positivity)
  exact_mod_cast Nat.le_of_dvd hd (pow_padicValNat_dvd (p := 2))

theorem subpower_gap {k : ℕ → ℝ} (hk : Tendsto k atTop atTop)
    {O : ℕ → Set (I → F)} (hv : ∀ i, v ∈ O i) (unit : ∀ i, ∀ x ∈ O i, x a = 1)
    (fin : ∀ᶠ i in atTop, 0 < saturationIndex (O i))
    (idx : Quiet atTop k (fun i => (saturationIndex (O i) : ℝ)))
    {ε : ℝ} (he : 0 < ε)
    (cong : ∀ᶠ i in atTop, ∀ x ∈ O i, ∀ j, ‖x j - v j‖ ≤ (k i ^ ε)⁻¹) :
    ∀ᶠ i in atTop, ∀ x ∈ O i, x = v := by
  filter_upwards [fin, idx _ (half_pos he), cong, hk.eventually (eventually_gt_atTop 1)]
    with i hi hidx hc hgt
  rw [Real.norm_natCast] at hidx
  apply index_gap (hv i) (unit i)
  intro x hx j
  have lt := hidx.trans_lt (Real.rpow_lt_rpow_of_exponent_lt hgt (half_lt_self he))
  have hs : (k i ^ ε)⁻¹ < (saturationIndex (O i) : ℝ)⁻¹ := by
    rw [← one_div, ← one_div]
    exact one_div_lt_one_div_of_lt (by exact_mod_cast hi) lt
  exact (hc x hx j).trans_lt (hs.trans_le (norm_lower hi))

#print axioms subpower_gap
end AbsoluteHodge.Bridge.RankTest
