module
public import Bridge.CuspDiskPower
import Mathlib.Tactic.Linarith

/-! A power modulus for the zero set of one holomorphic function,
including non-reduced and singular divisors. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.Disk.Shore
open Filter Set Metric Topology
set_option maxHeartbeats 2300000
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {f : E → ℂ} {x : E}

theorem local_power (hd : ∀ᶠ z in 𝓝 x, DifferentiableAt ℂ f z) (h0 : f x = 0) :
    ∃ N : ℕ, ∀ᶠ y in 𝓝 x, ∀ s : ℝ, 0 < s → s ≤ 1/2 → ‖f y‖ ≤ s^N →
      ∃ z, dist z y ≤ s ∧ f z = 0 := by
  by_cases h : ∀ᶠ z in 𝓝 x, f z = 0
  · exact ⟨1,h.mono fun y hy s hs _ _ => ⟨y,by simpa using hs.le,hy⟩⟩
  have hb : ∀ᶠ z in 𝓝 x, ‖f z‖ < 1 :=
    hd.self_of_nhds.continuousAt.norm.eventually (gt_mem_nhds (by simp [h0]))
  obtain ⟨a,pa,sub⟩ := Metric.mem_nhds_iff.mp (hd.and hb)
  obtain ⟨u,hu,ne⟩ : ∃ u ∈ ball x (min (a/4) (1/4)), f u ≠ 0 := by
    by_contra! no
    exact h (Filter.mem_of_superset (ball_mem_nhds _ (by positivity : 0 < min (a/4) (1/4))) (fun u hu => no u hu))
  let v := u-x
  have lv : ‖v‖ < a/4 ∧ ‖v‖ < 1/4 := by
    simpa [v,mem_ball,dist_eq_norm,lt_min_iff] using hu
  have cu := (sub (show u ∈ ball x a from mem_ball.mpr (by
    rw [dist_eq_norm]; exact lv.1.trans (by linarith)))).1.continuousAt
  obtain ⟨N,hN⟩ := exists_pow_lt_of_lt_one (norm_pos_iff.mpr ne) (by norm_num : (1:ℝ)/2 < 1)
  rw [div_pow,one_pow] at hN
  have test : ∀ᶠ y in 𝓝 x, 1/2^N < ‖f (y+v)‖ := by
    have c : ContinuousAt f (x+v) := by simpa [v] using cu
    have h : ContinuousAt (fun y => y + v) x := continuousAt_id.add continuousAt_const
    exact (c.comp (f := fun y => y + v) h).norm.eventually
      (lt_mem_nhds (by simpa [v] using hN))
  refine ⟨2*(N*4),?_⟩
  filter_upwards [test,ball_mem_nhds x (by positivity : 0 < a/4)] with y hy hxy
  intro s ps us small
  let g := fun w : ℂ => y + w • v
  have hg (w) (hw : w ∈ ball (0:ℂ) 3) : g w ∈ ball x a := by
    have dw : ‖w‖ < 3 := by simpa [mem_ball] using hw
    have e : dist (g w) y = ‖w‖ * ‖v‖ := by simp [dist_eq_norm,g,norm_smul]
    have l := mul_le_mul dw.le lv.1.le (norm_nonneg _) (by norm_num)
    exact mem_ball.mpr ((dist_triangle _ y _).trans_lt (by linarith [mem_ball.mp hxy]))
  have diff : DifferentiableOn ℂ (f ∘ g) (ball 0 3) := by
    intro w hw
    have d : DifferentiableAt ℂ g w  := by unfold g; fun_prop
    exact ((sub (hg w hw)).1.comp w d).differentiableWithinAt
  have ins : closedBall (0:ℂ) 2 ⊆ ball 0 3 := closedBall_subset_ball (by norm_num)
  have small' : ‖(f ∘ g) 0‖ ≤ (s/2)^(N*4) := by
    simp only [Function.comp_apply,g,zero_smul,add_zero]
    rw [pow_mul] at small
    exact small.trans (pow_le_pow_left₀ (by positivity) (by nlinarith) _)
  obtain ⟨w,hw,hz⟩ := disk_zero ps (by linarith)
    (fun w hw => diff.analyticAt (isOpen_ball.mem_nhds (ins hw)))
    (fun w hw => (sub (hg w (ins hw))).2.le)
    (N := N) (by simpa [g] using hy) small'
  refine ⟨g w,?_,hz⟩
  have dw : ‖w‖ ≤ 3*s := by simpa [mem_closedBall] using hw
  rw [dist_eq_norm,show g w - y = w • v from add_sub_cancel_left _ _,norm_smul]
  exact (mul_le_mul dw lv.2.le (norm_nonneg _) (by positivity)).trans (by linarith)

#print axioms local_power
end AbsoluteHodge.Bridge.Disk.Shore
