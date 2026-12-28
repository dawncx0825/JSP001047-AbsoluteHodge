module
public import Bridge.K1Mirror
public import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.AnnularComparison.PairedAnnuli

@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.K1
open OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.AnnularComparison
open OAI.Analysis.Harmonic InnerProductSpace Set Metric Real Filter
open scoped Topology
variable {δ : ℝ} {z w : ℂ}

variable (b : PairedAnnuli)

theorem shell_mean {g f : ℂ → ℝ} {ε : ℝ}
    (hg : Subharmonic g b.shell) (hf : ContinuousOn f (sphere 0 1))
    (hn : ∀ w ∈ sphere (0 : ℂ) 1, 0 ≤ f w)
    (inner : ∀ z : ℂ, ‖z‖ = b.low → g z ≤ f (mirror b z) + ε)
    (outer : ∀ z : ℂ, ‖z‖ = b.high → g z ≤ ε)
    (hs : exp (-b.S) / b.c ≤ 1/2) :
    g b.root ≤ (b.h + 8 * (exp (-b.S) / b.c)) * circleAverage f 0 1 + ε := by
  let d := exp (-b.S) / b.c
  let m := circleAverage f 0 1
  let A := (1-4*d)*m
  have test := (hg.add (mirror_sub b hf)).add (depth_sub b A)
  have bd := test.le_const b.compact_shell (a := ε)
  have bd' : g b.root + -poisson f 0 1 (mirror b b.root) + (1-b.h)*A ≤ ε := by
    rw [← b.depth_root]
    refine bd ?_ _ (b.domain_subset_shell b.root_mem)
    intro z hz
    change g z + -poisson f 0 1 (mirror b z) + (1-b.depth z)*A ≤ ε
    rcases rim_cases b hz with hz|hz
    · have unit : mirror b z ∈ sphere (0 : ℂ) 1 := by
        rw [mem_sphere_zero_iff_norm,norm_mirror,hz,b.low_pow,div_self (exp_ne_zero _)]
      rw [b.depth_low hz,poisson.of_sphere unit]
      linarith [inner z hz]
    · have small : ‖mirror b z‖ ≤ d := by
        rw [norm_mirror,hz,b.high_pow]
        exact div_le_div_of_nonneg_left (exp_pos _).le b.c_pos b.lt_right.le
      have low : A ≤ poisson f 0 1 (mirror b z) := (poisson_band hf hn small hs).1
      rw [b.depth_high hz]
      linarith [outer z hz]
  have hr : ‖mirror b b.root‖ ≤ d := by rw [norm_mirror,b.norm_root_pow]
  have up : poisson f 0 1 (mirror b b.root) ≤ (1+4*d)*m :=
    (poisson_band hf hn hr hs).2
  have hm : 0 ≤ m := by
    have h0 : (1-4*d)*m ≤ (1+4*d)*m := (poisson_band hf hn hr hs).1.trans up
    have hd : 0 < d := div_pos (exp_pos _) b.c_pos
    by_contra! hneg
    linarith [mul_neg_of_pos_of_neg hd hneg]
  have hd : 0 < d := div_pos (exp_pos _) b.c_pos
  change g b.root ≤ (b.h + 8*d)*m + ε
  dsimp only [A] at bd'
  linarith [mul_nonneg (mul_pos b.h_pos hd).le hm]
#print axioms shell_mean
end AbsoluteHodge.Bridge.K1

