module
public import OAI.NumberTheory.Transcendence.PeriodBounds.ReturnBounds.Coordinates
public import OAI.NumberTheory.Transcendence.Schanuel.PolynomialGap.Gap
import Mathlib.Data.Nat.Log

/-! Round the recurrent scales upwards to powers of two. Keep the
original integer scales for comparison with later approximation bounds. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.SeedDyadic
open Filter Real OAI.NumberTheory.Transcendence
open PeriodBounds.ReturnBounds

private def nextPow (u : ℕ) : ℕ := 2 ^ (Nat.log 2 u + 1)

private theorem nextPow_bounds {u : ℕ} (hu : 2 ≤ u) :
    u ≤ nextPow u ∧ nextPow u ≤ u^3 := by
  constructor
  · exact (Nat.lt_pow_succ_log_self (by decide : 1 < 2) u).le
  · have hx := Nat.pow_log_le_self 2 (show u ≠ 0 by omega)
    rw [nextPow,pow_succ]
    calc
      _ ≤ u * 2 := Nat.mul_le_mul_right _ hx
      _ ≤ u * u^2 := Nat.mul_le_mul_left _ (by nlinarith)
      _ = u^3 := by ring

private theorem round_scales {P : ℕ → Prop} (h : ∃ᶠ u in atTop, P u) :
    ∃ (s : Stage) (u : ℕ → ℕ), s.Dyadic ∧ StrictMono s.k ∧ Tendsto u atTop atTop ∧
      ∀ n, P (u n) ∧ 2 ≤ u n ∧ (u n : ℝ) ≤ s.k n ∧ s.k n ≤ (u n : ℝ)^3 := by
  choose f hf hp using fun x : ℕ => frequently_atTop.mp h (max (nextPow x + 1) (x+2))
  let u := fun i : ℕ => f ((f^[i]) 0)
  have hnext (i) : u (i+1) = f (u i) := by simp [u,Function.iterate_succ_apply']
  have hu (i) : 2 ≤ u i := by
    have := (le_max_right ..).trans (hf ((f^[i]) 0))
    unfold u
    omega
  have hmono : StrictMono u := strictMono_nat_of_lt_succ (fun i => by
    rw [hnext]
    have := (le_max_right ..).trans (hf (u i))
    omega)
  let k := fun i => (nextPow (u i) : ℝ)
  have lo (i) : (u i : ℝ) ≤ k i := Nat.cast_le.mpr (nextPow_bounds (hu i)).1
  have grow : Tendsto k atTop atTop := tendsto_atTop_mono lo
    (tendsto_natCast_atTop_atTop.comp hmono.tendsto_atTop)
  let s : Stage := ⟨k,fun i => le_trans (by exact_mod_cast hu i) (lo i),grow⟩
  refine ⟨s,u,fun i => ⟨Nat.log 2 (u i)+1,by simp [s,k,nextPow]⟩,?_,
    hmono.tendsto_atTop,fun i => ⟨hp _,hu i,lo i,?_⟩⟩
  · apply strictMono_nat_of_lt_succ
    intro i
    have he : nextPow (u i) < u (i+1) := by
      rw [hnext]
      exact (le_max_left ..).trans (hf (u i))
    exact lt_of_lt_of_le (Nat.cast_lt.mpr he) (lo (i+1))
  · change (nextPow (u i) : ℝ) ≤ _
    exact_mod_cast (nextPow_bounds (hu i)).2

open Schanuel.PolynomialGap

/-- The smaller exponent simultaneously absorbs the overshoot in the
size bound and makes the lower bound for evaluation strict. -/
theorem separates_of_gap {σ : Type} {a : σ → ℂ} {r K : ℝ} {u : ℕ}
    (hr : 0 < r) (hs : r < 1/10) (hu : 2 ≤ u) (hl : (u:ℝ) ≤ K)
    (hh : K ≤ (u:ℝ)^3) (hg : Gap a (amp u r) (amp u (1-r))) :
    Separates a (r/3) K := by
  have hu' : 1 < (u:ℝ) := by exact_mod_cast (show 1 < u from hu)
  have hb : K ^ (r/3) ≤ amp u r := calc
    _ ≤ ((u:ℝ)^3) ^ (r/3) := rpow_le_rpow (by linarith) hh (by positivity)
    _ = _ := by
      rw [← rpow_natCast_mul (Nat.cast_nonneg _),amp]
      norm_num
      ring_nf
  have hm : amp u (1-r) < K ^ (1-r/3) := calc
    _ < (u:ℝ) ^ (1-r/3) := rpow_lt_rpow_of_exponent_lt hu' (by linarith)
    _ ≤ _ := rpow_le_rpow (Nat.cast_nonneg _) hl (by linarith)
  intro P hP hsize
  refine lt_of_lt_of_le (exp_lt_exp.mpr (neg_lt_neg hm)) (hg hP ?_)
  refine ⟨hsize.1.trans hb,fun i => (hsize.2 i).trans (exp_le_exp.mpr ?_)⟩
  exact (sub_le_self _ (Nat.cast_nonneg _)).trans hb

theorem choose_stage {σ : Type} {a : σ → ℂ} {r : ℝ} (h : RecurrentGap a r) :
    ∃ (s : Stage) (κ : ℝ) (u : ℕ → ℕ), s.Dyadic ∧ StrictMono s.k ∧
      κ ∈ Set.Ioo (0:ℝ) 1 ∧ (∀ n, Separates a κ (s.k n)) ∧
      Tendsto u atTop atTop ∧
      (∀ n, 2 ≤ u n ∧ (u n : ℝ) ≤ s.k n ∧ s.k n ≤ (u n : ℝ)^3) := by
  obtain ⟨s,u,hd,hm,ht,hu⟩ := round_scales h.freq
  refine ⟨s,r/3,u,hd,hm,⟨by linarith [h.pos],by linarith [h.small]⟩,?_,ht,
    fun i => (hu i).2⟩
  intro i
  obtain ⟨hg,hi,hl,hh⟩ := hu i
  exact separates_of_gap h.pos h.small hi hl hh hg

end AbsoluteHodge.Bridge.SeedDyadic
