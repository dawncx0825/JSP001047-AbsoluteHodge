module
public import OAI.Analysis.Harmonic.Poisson
public import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.AnnularComparison.PairedAnnuli

@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.K1
open OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.AnnularComparison
open OAI.Analysis.Harmonic InnerProductSpace Set Metric Real Filter
open scoped Topology
variable {δ : ℝ} {z w : ℂ}

private lemma ratio {r d : ℝ} (hr : 0 ≤ r) (hb : r ≤ δ) (ht : δ ≤ 1/2)
    (hl : 1 - r ≤ d) (hu : d ≤ 1 + r) :
    1 - 4 * δ ≤ (1 - r^2) / d^2 ∧ (1 - r^2) / d^2 ≤ 1 + 4 * δ := by
  have hp : 0 < 1 - r := by linarith
  have hd : 0 < d := hp.trans_le hl
  have hh : 0 ≤ 1 - r^2 := by nlinarith
  constructor
  · refine le_trans ?_ (div_le_div_of_nonneg_left hh (by positivity) (pow_le_pow_left₀ hd.le hu 2))
    rw [le_div_iff₀ (by positivity : 0 < (1+r)^2)]
    have h : (1 - 4*δ) * (1+r) ≤ 1-r := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_right h (by positivity : 0 ≤ 1+r)]
  · refine le_trans (div_le_div_of_nonneg_left hh (by positivity : 0 < (1-r)^2)
      (pow_le_pow_left₀ hp.le hl 2)) ?_
    rw [div_le_iff₀ (by positivity : 0 < (1-r)^2)]
    have h : 1+r ≤ (1+4*δ)*(1-r) := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_right h hp.le]

theorem kernel_band (hz : ‖z‖ ≤ δ) (ht : δ ≤ 1/2) (hw : w ∈ sphere (0 : ℂ) 1) :
    1 - 4*δ ≤ poissonKernel 0 z w ∧ poissonKernel 0 z w ≤ 1 + 4*δ := by
  rw [poissonKernel_def,sub_zero,sub_zero,show ‖w‖ = 1 by simpa using hw,one_pow]
  have e : ‖w‖ = 1 := by simpa using hw
  exact ratio (norm_nonneg _) hz ht (by simpa [e] using norm_sub_norm_le w z)
    (by simpa [e] using norm_sub_le w z)

theorem poisson_band {f : ℂ → ℝ} (hf : ContinuousOn f (sphere 0 1))
    (hn : ∀ w ∈ sphere (0 : ℂ) 1, 0 ≤ f w) (hz : ‖z‖ ≤ δ) (ht : δ ≤ 1/2) :
    (1 - 4*δ) * circleAverage f 0 1 ≤ poisson f 0 1 z ∧
    poisson f 0 1 z ≤ (1 + 4*δ) * circleAverage f 0 1 := by
  have inside : z ∈ ball (0:ℂ) 1 := mem_ball_zero_iff.mpr (by linarith)
  have fi := hf.circleIntegrable (by norm_num)
  rw [poisson.of_ball inside, ← smul_eq_mul (1-4*δ) (circleAverage f 0 1),
    ← smul_eq_mul (1+4*δ) (circleAverage f 0 1), ← circleAverage_smul, ← circleAverage_smul]
  constructor
  · apply circleAverage_mono fi.const_smul (poisson.cInt hf inside)
    rw [abs_one]
    exact fun w hw => mul_le_mul_of_nonneg_right (kernel_band hz ht hw).1 (hn w hw)
  · apply circleAverage_mono (poisson.cInt hf inside) fi.const_smul
    rw [abs_one]
    exact fun w hw => mul_le_mul_of_nonneg_right (kernel_band hz ht hw).2 (hn w hw)
#print axioms poisson_band
end AbsoluteHodge.Bridge.K1
