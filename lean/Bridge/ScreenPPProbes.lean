module
public import Bridge.ScreenPPShift

/-! Use dyadic shifts as a countable family of tests, and deduce contraction from sweep conservation and the sum estimate. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.PP

open OAI.NumberTheory.Transcendence.PeriodBounds
open LimitStates Filter FullBand
open scoped Topology

attribute [local instance] FullBandLaws.holds

variable [Digit] {Ω I : Type} [Finite I] {B : Batch Ω} [B.VanishingBatch]
    {t : Therm} {a b : BandFamily B t I} {r s : ℝ} {x y : FullBand B t I}

def shiftedCost {A : Arena} (n : ℕ) (x y : StateSpace A t I) : ℝ :=
  (x.Ds ((1/2 : ℝ)^n) y).toReal + (y.Ds ((1/2 : ℝ)^n) x).toReal

lemma shiftedCost_bound (ha : a.Shows x) (hb : b.Shows y) (n : ℕ) :
    B.eval (fun i => shiftedCost n (a i) (b i)) =
      x.Dshift ((1/2 : ℝ)^n) y + y.Dshift ((1/2 : ℝ)^n) x := by
  rw [← ha.Dshift hb (by positivity : 0 ≤ (1/2 : ℝ)^n),
    ← hb.Dshift ha (by positivity : 0 ≤ (1/2 : ℝ)^n)]
  exact B.eval_add _ _

lemma test_shift (ha : a.Shows x) (hb : b.Shows y) (h : NearShift x y r)
    (n : ℕ) (ε : ℝ) (he : r < ε) :
    ∀ᶠ i in B.U, |B.weight i * shiftedCost n (a i) (b i)| ≤ ε := by
  have v := h ((1/2 : ℝ)^n) (by positivity)
  rw [← shiftedCost_bound ha hb, ← OAI.Analysis.trim_const] at v
  have g := (OAI.Analysis.trim_le_iff.mp v) (ε-r) (sub_pos.mpr he)
  filter_upwards [g] with i hi
  have hn : 0 ≤ shiftedCost n (a i) (b i) := add_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg
  rw [abs_of_nonneg (mul_nonneg (B.nonneg i) hn)]
  rw [show r + (ε-r) = ε by ring] at hi
  exact hi.le

lemma test_limit (ha : a.Shows x) (hb : b.Shows y)
    (h : ∀ n, Tendsto (fun i => B.weight i * shiftedCost n (a i) (b i))
      B.U (𝓝 0)) : NearShift x y 0 := by
  intro s hs
  obtain ⟨n, hn⟩ := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2)
    (by norm_num)).eventually (ge_mem_nhds hs) |>.exists
  have hp : 0 ≤ (1/2 : ℝ)^n := by positivity
  refine (add_le_add (shift_anti x y hp hn) (shift_anti y x hp hn)).trans ?_
  rw [← shiftedCost_bound ha hb, B.eval_eq_zero_iff.mpr (h n), map_zero]

variable {u v u' v' x' y' : FullBand B t I}

omit [B.VanishingBatch] in
lemma near_lift (ha : NearShift x u r) (hb : NearShift y v s)
    (le : ∀ z : ℝ, 0 < z →
      x'.Dshift z u' + y'.Dshift z v' ≤ x.Dshift z u + y.Dshift z v ∧
      u'.Dshift z x' + v'.Dshift z y' ≤ u.Dshift z x + v.Dshift z y)
    (eq : ∀ z : ℝ, 0 < z →
      x'.Dshift z u' = y'.Dshift z v' ∧ u'.Dshift z x' = v'.Dshift z y') :
    NearShift x' u' ((r+s)/2) ∧ NearShift y' v' ((r+s)/2) := by
  have zbound (z : ℝ) (hz : 0 < z) :
      y'.Dshift z v' + v'.Dshift z y' ≤ algebraMap ℝ _ ((r+s)/2) := by
    have h := add_le_add (le z hz).1 (le z hz).2
    rw [(eq z hz).1, (eq z hz).2, add_add_add_comm, ← two_mul,
      add_add_add_comm (x.Dshift z u)] at h
    have g := h.trans (add_le_add (ha z hz) (hb z hz))
    rw [← map_add] at g
    apply le_of_mul_le_mul_left _ (by norm_num : (0:Ht B.U) < 2)
    rwa [← map_ofNat (algebraMap ℝ (Ht B.U)) 2, ← map_mul, mul_div_cancel₀ _ (by norm_num),
      map_ofNat]
  refine ⟨fun z hz => ?_, zbound⟩
  rw [(eq z hz).1, (eq z hz).2]
  exact zbound z hz

end AbsoluteHodge.Bridge.PP
