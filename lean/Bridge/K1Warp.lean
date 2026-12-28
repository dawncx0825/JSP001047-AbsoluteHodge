module
public import Bridge.K1Root
public import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.CompositeHeights.Accounts
import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.PuiseuxBounds.FrameOrderProof
import OAI.NumberTheory.Transcendence.LocalEstimates.EmbeddingRates.Rates

/-! The common order at level n differs from that at level one only by
a power of the digit prime. Consequently its logarithmic size is linear
in n, with the growing finite-place term confined to that prime. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.K1
open OAI.NumberTheory.Transcendence PeriodBounds HodgeBounds CompositeHeights
open PuiseuxBounds Real Arith
variable [Digit] (V : Chapel)

def blockSize : ℕ := ∑ j : V.J, Fintype.card (V.f j).I ^ 2

lemma warp_prod (n : ℕ) :
    (warp V n).val = ∏ j : V.J, Nat.card ((V.f j).group (max 1 n)) := by
  let m : ℕ+ →* ℕ := ⟨⟨PNat.val,rfl⟩,fun _ _ => rfl⟩
  exact map_prod m _ _

lemma warp_ratio (n : ℕ) :
    (warp V n).val = (warp V 1).val * Digit.val ^ ((n-1) * blockSize V) := by
  rw [warp_prod,warp_prod,blockSize,Finset.mul_sum,← Finset.prod_pow_eq_pow_sum,
    ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun j _ => ?_
  have h := DipFacts.of_prerequisites.ratio (V.f j).I Nat.one_pos (le_max_left 1 n)
  have sub : max 1 n - 1 = n - 1 := by omega
  rw [sub] at h
  exact h

lemma warp_dvd (n : ℕ) (j : V.J) {u : ℕ} (h : usesLevel n u) :
    Nat.card ((V.f j).group u) ∣ (warp V n).val := by
  rw [warp_prod]
  refine dvd_trans ?_ (Finset.dvd_prod_of_mem _ (Finset.mem_univ j))
  exact Dvd.intro _ (DipFacts.of_prerequisites.ratio (V.f j).I h.1 h.2).symm

lemma warp_good {I : Type} {a : Hour V I} {W : Sites V} {n : ℕ} {L : Roster V}
    (h : Clean a W) (ok : L.Ok n) :
    (L.rig a (warp V n)).Good W := by
  refine ⟨⟨h.center,h.point⟩,?_,fun j => warp_dvd V n _ (ok j)⟩
  intro j
  have e := (ok j).1
  let i := (V.f (L.j j)).I
  exact ⟨Dip.drop i e,DipFacts.of_prerequisites.surj i e,
    DipFacts.of_prerequisites.group i Nat.one_pos e,⟨(V.f (L.j j)).tower.lower e⟩⟩

lemma warp_size : ∃ c : ℝ, 0 < c ∧ ∀ n, Real.log (warp V n).val ≤ c * (1 + n) := by
  let A := Real.log (warp V 1).val
  let B := (blockSize V : ℝ) * Real.log Digit.val
  have ha : 0 ≤ A := log_natCast_nonneg _
  have hb : 0 ≤ B := mul_nonneg (Nat.cast_nonneg _) (log_natCast_nonneg _)
  refine ⟨1 + A + B, by positivity,fun n => ?_⟩
  rw [warp_ratio,Nat.cast_mul,Nat.cast_pow,log_mul
    (Nat.cast_ne_zero.mpr (warp V 1).pos.ne') (pow_ne_zero _ (Nat.cast_ne_zero.mpr Digit.prime.ne_zero)),log_pow,Nat.cast_mul,mul_assoc]
  change A + ((n-1 : ℕ) : ℝ) * B ≤ _
  have le : ((n-1 : ℕ):ℝ) ≤ n := by exact_mod_cast Nat.sub_le n 1
  nlinarith [mul_le_mul_of_nonneg_right le hb]

def baseCost (v : Option Nat.Primes) : ℝ :=
  1 + log⁺ ‖((warp V 1).val : completedAt v)⁻¹‖ +
    (blockSize V : ℝ) * log⁺ ‖(Digit.val : completedAt v)⁻¹‖

lemma baseCost_nonneg (v : Option Nat.Primes) : 0 ≤ baseCost V v :=
  add_nonneg (add_nonneg zero_le_one posLog_nonneg)
    (mul_nonneg (Nat.cast_nonneg _) posLog_nonneg)

omit [Digit] in
private lemma digit_vanish (p : ℕ) (hp : p.Prime) (v : Option Nat.Primes)
    (h : v.map (·.val) ≠ some p) : log⁺ ‖(p : completedAt v)⁻¹‖ = 0 := by
  cases v with
  | none =>
    change log⁺ ‖(p : ℂ)⁻¹‖ = 0
    rw [norm_inv,Complex.norm_natCast,posLog_apply,log_inv]
    simp [log_natCast_nonneg]
  | some u =>
    have hne : u.val ≠ p := fun eq => h (congrArg some eq)
    have hu : ¬u.val ∣ p := u.2.coprime_iff_not_dvd.mp ((Nat.coprime_primes u.2 hp).mpr hne)
    rw [norm_inv,LocalEstimates.Facet.norm_completed_nat hu,inv_one]
    simp

lemma warp_strain (n : ℕ) (v : Option Nat.Primes) :
    1 + log⁺ ‖((warp V n).val : completedAt v)⁻¹‖ ≤
    baseCost V v * (if v.map (·.val) = some Digit.val then (1+n : ℝ) else 1) := by
  rw [warp_ratio,Nat.cast_mul,Nat.cast_pow,mul_inv,← inv_pow,norm_mul,norm_pow]
  refine (add_le_add_right posLog_mul 1).trans ?_
  rw [posLog_pow,Nat.cast_mul]
  unfold baseCost
  split
  · have h : ((n-1 : ℕ):ℝ) ≤ n := by exact_mod_cast Nat.sub_le n 1
    have ht : 0 ≤ (blockSize V : ℝ) * log⁺ ‖(Digit.val : completedAt v)⁻¹‖ :=
      mul_nonneg (Nat.cast_nonneg _) posLog_nonneg
    have hh : 0 ≤ log⁺ ‖((warp V 1).val : completedAt v)⁻¹‖ := posLog_nonneg
    nlinarith [mul_le_mul_of_nonneg_right h ht]
  · rename_i h
    rw [digit_vanish Digit.val Digit.prime v h]
    simp

end AbsoluteHodge.Bridge.K1
