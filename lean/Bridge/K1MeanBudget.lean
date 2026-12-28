module
public import Bridge.K1ShellCalls

@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.K1
open OAI.NumberTheory.Transcendence PeriodBounds HodgeBounds AnnularComparison
open Filter Topology Real

def surcharge (c c' S : ℝ) :=
  8 * (exp (-S) / c) * (S + log c') / (log c' - log c)

lemma inflation_eq (b : PairedAnnuli) : inflation b = 1 + surcharge b.c b.c' b.S := by
  rw [inflation,add_div,div_self b.h_pos.ne',PairedAnnuli.h,div_div_eq_mul_div,surcharge]

lemma surcharge_nonneg (b : PairedAnnuli) : 0 ≤ surcharge b.c b.c' b.S :=
  div_nonneg (mul_nonneg (mul_nonneg (by norm_num) (div_pos (exp_pos _) b.c_pos).le)
    b.log_margin_pos.le) (sub_pos.mpr (log_lt_log b.c_pos b.lt_right)).le

theorem surcharge_zero (c c' : ℝ) : Tendsto (surcharge c c') atTop (𝓝 0) := by
  have h := (tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).add
    (tendsto_exp_neg_atTop_nhds_zero.const_mul (log c'))
  have hl : Tendsto (fun S : ℝ => (8/c) * (S * exp (-S) + log c' * exp (-S)) /
      (log c' - log c)) atTop (𝓝 0) := by
    simpa using (h.const_mul (8/c)).div_const (log c'-log c)
  apply hl.congr'
  filter_upwards with S
  unfold surcharge
  ring

def meanCost (A d e : ℝ) := d * (2*A^2) + 2 * √2 * A * e

lemma mean_budget {a A d e I : ℝ} (ha : 0 ≤ a) (hA : a ≤ A) (hd : 0 ≤ d)
    (he : 0 ≤ e) (hi : 0 ≤ I) (h : √2 * a ≤ √((1+d)*I)+e) :
    2*a^2 ≤ I + meanCost A d e := by
  have h0 : 0 ≤ A := ha.trans hA
  unfold meanCost
  by_cases small : I ≤ 2*A^2
  · have hs := Real.sq_sqrt (show 0 ≤ (1+d)*I by positivity)
    have rt : (√2 * a)^2 = 2*a^2 := by rw [mul_pow,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
    have lhs : (√2*a)^2 ≤ (1+d)*I + 2*√2*a*e := by
      nlinarith only [hs,sq_nonneg (√2*a - √((1+d)*I)),
        mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ √2*a)]
    rw [rt] at lhs
    linarith only [lhs,mul_le_mul_of_nonneg_left small hd,
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hA (by positivity : 0 ≤ 2*√2)) he]
  · exact le_add_of_le_of_nonneg (le_trans (by gcongr) (le_of_not_ge small)) (by positivity)

#print axioms mean_budget
#print axioms surcharge_zero
end AbsoluteHodge.Bridge.K1
