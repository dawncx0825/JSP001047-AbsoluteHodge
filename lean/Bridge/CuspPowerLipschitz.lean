module
public import Bridge.CuspLocalPower
public import Mathlib.Analysis.Calculus.ContDiff.RCLike

/-! Vanishing of a smooth scalar on a divisor yields a power
estimate, uniformly on a neighborhood instead of merely pointwise. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.Disk.Shore
open Filter Set Metric Topology
set_option maxHeartbeats 2500000
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedSpace ℝ E] {f g : E → ℂ} {x : E} {c : ℝ}

theorem power_control (hd : ∀ᶠ z in 𝓝 x, DifferentiableAt ℂ f z) (h0 : f x = 0)
    (hg : ContDiffAt ℝ 1 g x) (hz : ∀ᶠ z in 𝓝 x, f z = 0 → g z = 0) (hc : 0 < c) :
    ∃ (N : ℕ) (δ : ℝ), 0 < δ ∧ ∀ᶠ y in 𝓝 x, ∀ u : ℝ, 0 < u → u ≤ δ →
      ‖f y‖^4 ≤ u^N → ‖g y‖ ≤ u*c := by
  obtain ⟨N,hN⟩ := local_power hd h0
  obtain ⟨K,t,ht,L⟩ := hg.exists_lipschitzOnWith
  obtain ⟨d,pd,sub⟩ := Metric.mem_nhds_iff.mp (inter_mem ht hz)
  refine ⟨(2*N)*4,min (1/2) (min (d/2) (c/(K+1))),by positivity,?_⟩
  filter_upwards [hN,ball_mem_nhds x (by positivity : 0 < d/2)] with y hy hxy
  intro u pu hu h
  obtain ⟨a,b,e⟩ := (show u ≤ 1/2 ∧ u ≤ d/2 ∧ u ≤ c/(K+1) by
    simpa only [le_min_iff] using hu)
  have uu : u^2 ≤ u := by nlinarith
  rw [pow_mul,pow_mul] at h
  obtain ⟨z,hz',q⟩ := hy (u^2) (by positivity) (uu.trans a)
    (le_of_pow_le_pow_left₀ (by decide : (4:ℕ) ≠ 0) (by positivity) h)
  have h1 := sub (show z ∈ ball x d from mem_ball.mpr
    ((dist_triangle z y x).trans_lt (by linarith [mem_ball.mp hxy])))
  have h2 := sub (show y ∈ ball x d from mem_ball.mpr (by linarith [mem_ball.mp hxy]))
  have g0 : g z = 0 := h1.2 q
  have t1 := L.dist_le_mul y h2.1 z h1.1
  rw [g0,dist_zero_right,dist_comm y] at t1
  have t2 : (K:ℝ)*u ≤ c := by linarith [(le_div_iff₀ (by positivity : 0 < (K:ℝ)+1)).mp e]
  exact t1.trans ((mul_le_mul_of_nonneg_left hz' K.coe_nonneg).trans (by
    rw [sq,← mul_assoc,mul_comm _ c]
    exact mul_le_mul_of_nonneg_right t2 pu.le))

#print axioms power_control
end AbsoluteHodge.Bridge.Disk.Shore
