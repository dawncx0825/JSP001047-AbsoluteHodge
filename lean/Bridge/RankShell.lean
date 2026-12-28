module
public import Bridge.RankGap

/-! Dyadic squaring and a single forbidden distance, following the idea
of Fu (2612.01938v1), (4.1) and Proposition 4.4. The quantitative cutoff
uses only the two-adic valuation of the saturation index. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.RankTest
open Matrix Filter OAI.NumberTheory.Transcendence PeriodBounds.ArithmeticOrbits
local notation "F" => ℚ_[2]
variable {I : Type} [DecidableEq I] [Fintype I] {G : Subgroup (GL I F)}
    {v : I → F} {a : I}

def LevelFour (G : Subgroup (GL I F)) : Prop :=
  ∀ g ∈ G, ∀ i j, ‖(g.val - 1) i j‖ ≤ 1/4

def AtDepth (v : I → F) (g : GL I F) (s : ℕ) : Prop :=
  (∀ i, ‖(g.val *ᵥ v - v) i‖ ≤ ((2:ℝ)^s)⁻¹) ∧
    ∃ i, ‖(g.val *ᵥ v - v) i‖ = ((2:ℝ)^s)⁻¹

private theorem short_sum (f : I → F) {r : ℝ} (hr : 0 ≤ r)
    (h : ∀ i, ‖f i‖ ≤ r) : ‖∑ i, f i‖ ≤ r := by
  suffices ∀ S : Finset I, ‖∑ i ∈ S, f i‖ ≤ r from this _
  intro S
  induction S using Finset.induction_on with
  | empty => simpa using hr
  | @insert i S hi ih =>
    rw [Finset.sum_insert hi]
    exact (Padic.nonarchimedean ..).trans (max_le (h i) ih)

private theorem max_norm {x y : F} (hy : ‖y‖ < ‖x‖) : ‖x + y‖ = ‖x‖ := by
  refine le_antisymm ((Padic.nonarchimedean ..).trans (max_le le_rfl hy.le)) ?_
  have h := Padic.nonarchimedean (x+y) (-y)
  rw [add_neg_cancel_right,norm_neg] at h
  exact (le_max_iff.mp h).resolve_right hy.not_ge

theorem next_depth (h : LevelFour G) {g : GL I F} (hg : g ∈ G) {s : ℕ}
    (hs : AtDepth v g s) : AtDepth v (g*g) (s+1) := by
  let z := g.val *ᵥ v - v
  have err (j : I) : ‖((g.val - 1) *ᵥ z) j‖ ≤ (1/4) * ((2:ℝ)^s)⁻¹ := by
    refine short_sum (fun i => (g.val - 1) j i * z i) (by positivity) fun i => ?_
    rw [norm_mul]
    exact mul_le_mul (h g hg j i) (hs.1 i) (norm_nonneg _) (by norm_num)
  have decomp : (g*g).val *ᵥ v - v = (2:F) • z + (g.val - 1) *ᵥ z := by
    rw [Units.val_mul,← mulVec_mulVec,sub_mulVec,one_mulVec,two_smul]
    dsimp [z]
    rw [mulVec_sub]
    abel
  have half : ‖(2:F)‖ = (2:ℝ)⁻¹ := by simpa using (Padic.norm_p (p := 2))
  have e : (1/4) * ((2:ℝ)^s)⁻¹ < ((2:ℝ)^(s+1))⁻¹ := by
    rw [pow_succ,_root_.mul_inv_rev]
    exact mul_lt_mul_of_pos_right (by norm_num) (by positivity)
  unfold AtDepth
  rw [decomp]
  constructor
  · intro i
    refine (Padic.nonarchimedean ..).trans (max_le ?_ ((err i).trans e.le))
    change ‖(2:F) * z i‖ ≤ _
    rw [norm_mul,half,pow_succ,_root_.mul_inv_rev]
    exact mul_le_mul_of_nonneg_left (hs.1 i) (by positivity)
  · obtain ⟨i,hi⟩ := hs.2
    refine ⟨i,?_⟩
    have u : ‖(2:F) * z i‖ = ((2:ℝ)^(s+1))⁻¹ := by
      rw [norm_mul,half,show ‖z i‖ = _ from hi,pow_succ,_root_.mul_inv_rev]
    exact (max_norm ((err i).trans_lt (e.trans_eq u.symm))).trans u

theorem realize_depth (h : LevelFour G) (hv : ∀ j, ‖v j‖ ≤ 1)
    {g : GL I F} (hg : g ∈ G) {s : ℕ} {i : I}
    (hi : ((2:ℝ)^s)⁻¹ ≤ ‖(g.val *ᵥ v - v) i‖) :
    ∃ u ∈ G, AtDepth v u s := by
  let z := g.val *ᵥ v - v
  obtain ⟨j,_,hj⟩ := Finset.exists_max_image Finset.univ (fun j => ‖z j‖)
    ⟨i,Finset.mem_univ _⟩
  have he := hi.trans (hj i (Finset.mem_univ _))
  have nz : z j ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le (by positivity) he)
  have bound : ‖z j‖ ≤ 1 := by
    have e : z = (g.val - 1) *ᵥ v := by rw [sub_mulVec,one_mulVec]
    rw [e]
    refine short_sum (fun l => (g.val - 1) j l * v l) zero_le_one fun l => ?_
    rw [norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) (hv l)).trans ((h g hg j l).trans (by norm_num))
  let x : ℤ_[2] := ⟨z j,bound⟩
  have hx : x ≠ 0 := fun h0 => nz (congrArg (fun y : ℤ_[2] => (y : F)) h0)
  have norm : ‖z j‖ = ((2:ℝ)^x.valuation)⁻¹ := by
    change ‖x‖ = _
    rw [PadicInt.norm_eq_zpow_neg_valuation hx,zpow_neg,zpow_natCast]
    norm_num
  rw [norm] at he
  have small : x.valuation ≤ s := (pow_le_pow_iff_right₀ (by norm_num : (1:ℝ) < 2)).mp
    ((inv_le_inv₀ (by positivity) (by positivity)).mp he)
  have first : AtDepth v g x.valuation :=
    ⟨fun l => (hj l (Finset.mem_univ _)).trans_eq norm, j,norm⟩
  clear he hi
  induction s, small using Nat.le_induction with
  | base => exact ⟨g,hg,first⟩
  | succ t _ ih =>
    obtain ⟨a,ha,u⟩ := ih
    exact ⟨a*a,G.mul_mem ha ha,next_depth h ha u⟩

def columns (G : Subgroup (GL I F)) (v : I → F) := (fun g => g.val *ᵥ v) '' (G : Set (GL I F))

theorem fixed_of_depth (h : LevelFour G) (hv : ∀ j, ‖v j‖ ≤ 1)
    (unit : ∀ g ∈ G, (g.val *ᵥ v) a = 1)
    (finite : 0 < saturationIndex (columns G v))
    {s : ℕ} (price : padicValNat 2 (saturationIndex (columns G v)) ≤ s)
    (avoid : ∀ g ∈ G, ¬ AtDepth v g s) :
    ∀ g ∈ G, g.val *ᵥ v = v := by
  have mem : v ∈ columns G v := ⟨1,G.one_mem,by simp⟩
  have norm : ((2:ℝ)^s)⁻¹ ≤ ‖(saturationIndex (columns G v) : F)‖ := by
    rw [Padic.norm_eq_zpow_neg_valuation (Nat.cast_ne_zero.mpr finite.ne'),
      Padic.valuation_natCast,zpow_neg,zpow_natCast]
    norm_num
    exact (inv_le_inv₀ (by positivity) (by positivity)).mpr
      (pow_le_pow_right₀ (by norm_num) price)
  have eq : ∀ x ∈ columns G v, x = v := by
    refine index_gap (a := a) mem ?_ ?_
    · rintro _ ⟨g,hg,rfl⟩
      exact unit _ hg
    · rintro _ ⟨g,hg,rfl⟩ j
      refine lt_of_lt_of_le (lt_of_not_ge ?_) norm
      intro big
      obtain ⟨u,hu,bad⟩ := realize_depth h hv hg big
      exact avoid u hu bad
  exact fun g hg => eq _ ⟨g,hg,rfl⟩

#print axioms fixed_of_depth
end AbsoluteHodge.Bridge.RankTest
