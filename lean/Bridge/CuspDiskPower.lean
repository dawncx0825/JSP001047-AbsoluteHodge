module
public import Mathlib.Analysis.Complex.AbsMax
public import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.AnnularComparison.AnnulusEstimates
import Mathlib.Tactic.Linarith

/-! A direct quantitative substitute for the distance inequality for
analytic hypersurfaces. On a unit disk family a single nonzero test
value gives an order bound, by applying the maximum principle on an
annulus, followed by Harnack's inequality on an inner disk. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.Disk.Shore
open OAI.Analysis.Harmonic
open OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.AnnularComparison
open Metric Set Real InnerProductSpace
set_option maxHeartbeats 2600000
variable {f : ℂ → ℂ} {s : ℝ} {N : ℕ}

theorem annulus_large (hs : 0 < s) (hu : s ≤ 1)
    (hf : AnalyticOnNhd ℂ f (closedBall 0 2)) (hb : ∀ w ∈ closedBall (0:ℂ) 2, ‖f w‖ ≤ 1)
    (ht : (1:ℝ) / 2^N < ‖f 1‖) :
    ∃ w ∈ sphere (0:ℂ) s, (s/2)^N < ‖f w‖ := by
  let U := closedBall (0:ℂ) 2 \ ball 0 s
  have hc : IsCompact U := (isCompact_closedBall ..).diff isOpen_ball
  have hd : DiffContOnCl ℂ (fun z => f z / z^N) U := by
    refine hc.isClosed.diffContOnCl_iff.mpr ((hf.differentiableOn.mono
      (show U ⊆ closedBall (0:ℂ) 2 from sdiff_subset)).div (differentiableOn_id.pow _) ?_)
    intro z hz
    exact pow_ne_zero _ (dist_pos.mp (hs.trans_le (not_lt.mp hz.2)))
  have ho : (1:ℂ) ∈ closure U := subset_closure
    (show (1:ℂ) ∈ U from ⟨by simp [mem_closedBall],by simpa [mem_ball] using hu⟩)
  by_contra! h
  apply ht.not_ge
  have ha : ∀ z ∈ frontier U, ‖f z / z^N‖ ≤ (1:ℝ) / 2^N := by
    intro z hz
    have k := frontier_inter_subset (closedBall (0:ℂ) 2) (ball 0 s)ᶜ hz
    rw [frontier_compl] at k
    rw [norm_div,norm_pow]
    rcases k with k|k
    · have he := frontier_closedBall_subset_sphere k.1
      rw [show ‖z‖ = 2 by simpa [mem_sphere] using he]
      exact div_le_div_of_nonneg_right (hb _ (sphere_subset_closedBall he)) (by positivity)
    · have he := frontier_ball_subset_sphere k.2
      have e : ‖z‖ = s := by simpa [mem_sphere] using he
      rw [e,div_le_iff₀ (pow_pos hs _),one_div,inv_mul_eq_div,← div_pow]
      exact h z he
  simpa using Complex.norm_le_of_forall_mem_frontier_norm_le hc.isBounded hd ha ho

theorem disk_zero (hs : 0 < s) (hu : 3 * s ≤ 2)
    (hf : AnalyticOnNhd ℂ f (closedBall 0 2)) (hb : ∀ w ∈ closedBall (0:ℂ) 2, ‖f w‖ ≤ 1)
    (ht : (1:ℝ) / 2^N < ‖f 1‖) (h0 : ‖f 0‖ ≤ (s/2)^(N*4)) :
    ∃ w ∈ closedBall (0:ℂ) (3*s), f w = 0 := by
  obtain ⟨w,hw,h⟩ := annulus_large hs (by linarith) hf hb ht
  have e : dist w 0 = s := mem_sphere.mp hw
  by_contra! hn
  have sm : closedBall w (2*s) ⊆ closedBall (0:ℂ) (3*s) := by
    intro z hz
    exact (dist_triangle z w 0).trans (by linarith [mem_closedBall.mp hz])
  have sub := sm.trans (closedBall_subset_closedBall hu)
  have hm : HarmonicOnNhd (fun z => log ‖f z‖) (closedBall w (2*s)) :=
    fun z hz => (hf z (sub hz)).harmonicAt_log_norm (hn z (sm hz))
  have h1 : Subharmonic (fun z => log ‖f z‖) (closedBall w (2*s)) :=
    Subharmonic.harmonicOnNhd hm
  have h2 : Subharmonic (fun z => -log ‖f z‖) (closedBall w (2*s)) :=
    Subharmonic.harmonicOnNhd (fun z hz => (hm z hz).neg)
  have H := local_harnack (by positivity : 0 < 2*s) h2 (h1.congr (fun _ _ => neg_neg _))
    (fun z hz => neg_nonneg.mpr (Real.log_nonpos (norm_nonneg _)
      (hb z (sub (sphere_subset_closedBall hz)))))
    (show dist 0 w ≤ 2*s/2 by rw [dist_comm,e];linarith)
  have a : 0 < ‖f 0‖ := norm_pos_iff.mpr (hn 0 (mem_closedBall_self (by positivity)))
  have b : 0 < ‖f w‖ := (by positivity : 0 < (s/2)^N).trans h
  have q : ‖f w‖^4 ≤ ‖f 0‖ := by
    rw [← Real.log_le_log_iff (pow_pos b _) a,Real.log_pow]
    norm_num
    linarith
  rw [pow_mul] at h0
  exact (pow_lt_pow_left₀ h (by positivity) (by decide : (4:ℕ) ≠ 0)).not_ge (q.trans h0)

#print axioms annulus_large
#print axioms disk_zero
end AbsoluteHodge.Bridge.Disk.Shore
