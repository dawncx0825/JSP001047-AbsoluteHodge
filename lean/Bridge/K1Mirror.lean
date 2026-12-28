module
public import Bridge.K1PoissonBand
public import OAI.Analysis.Harmonic.Composition
public import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.AnnularComparison.PairedAnnuli

@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.K1
open OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.AnnularComparison
open OAI.Analysis.Harmonic InnerProductSpace Set Metric Real Filter
open scoped Topology
variable {δ : ℝ} {z w : ℂ}

variable (b : PairedAnnuli)
def mirror (z : ℂ) := (exp (-b.S) : ℂ) / z ^ b.e.val

lemma norm_mirror (z : ℂ) : ‖mirror b z‖ = exp (-b.S) / ‖z‖ ^ b.e.val := by
  rw [mirror,norm_div,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (exp_pos _)]

lemma mirror_sub {f : ℂ → ℝ} (hf : ContinuousOn f (sphere 0 1)) :
    Subharmonic ((-poisson f 0 1) ∘ mirror b) b.shell := by
  have h : Subharmonic (-poisson f 0 1) (closedBall 0 1) := by
    refine Subharmonic.harmonic (poisson.continuousOn hf).neg ?_
    rw [interior_closedBall _ one_ne_zero]
    exact (poisson.harmonic hf).neg
  apply h.comp_analytic
  · intro z hz
    exact analyticAt_const.div (analyticAt_id.pow _) (pow_ne_zero _ (b.ne_zero hz))
  · intro z hz
    rw [mem_closedBall_zero_iff,norm_mirror]
    exact (div_le_one (b.norm_pow_pos hz)).mpr hz.1

lemma depth_sub (A : ℝ) :
    Subharmonic (fun z => (1 - b.depth z) * A) b.shell := by
  apply Subharmonic.harmonicOnNhd
  intro z hz
  have hl : HarmonicAt (fun w : ℂ => log (‖w‖ ^ b.e.val)) z := by
    simp_rw [← norm_pow]
    exact (analyticAt_id.pow _).harmonicAt_log_norm (pow_ne_zero _ (b.ne_zero hz))
  simp only [PairedAnnuli.depth,div_eq_inv_mul,mul_comm _ A]
  exact ((harmonicAt_const 1).sub (((harmonicAt_const (log b.c')).sub hl).const_smul
    (c := (b.S + log b.c')⁻¹))).const_smul (c := A)

lemma rim_cases (hz : z ∈ frontier b.shell) : ‖z‖ = b.low ∨ ‖z‖ = b.high := by
  have m := b.mem_shell.mp (b.isClosed_shell.closure_subset hz.1)
  by_contra! hn
  exact hz.2 (interior_maximal b.domain_subset_shell b.isOpen_domain
    (b.mem_domain.mpr ⟨lt_of_le_of_ne m.1 (Ne.symm hn.1),lt_of_le_of_ne m.2 hn.2⟩))

#print axioms mirror_sub
#print axioms depth_sub
#print axioms rim_cases
end AbsoluteHodge.Bridge.K1
