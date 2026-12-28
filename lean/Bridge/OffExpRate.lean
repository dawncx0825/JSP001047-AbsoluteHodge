module
public import Bridge.OffRate

/-! A positive exponential rate holds on each convergent net, and hence
eventually dominates any variable positive exponent tending to zero. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.Affine.Pencil.Off
open OAI.NumberTheory.Transcendence Analytic Filter Topology
open PeriodBounds.MarkedSystems.Puiseux
set_option maxHeartbeats 1400000

theorem clock_exp {r : ℕ} (hr : r ≠ 0) {C : ℝ} (pc : 0 < C) :
    ∀ᶠ y : ℝ in atTop, ‖clock r y‖ * C ≤ Real.exp (-Real.pi * y) := by
  have grow : Tendsto (fun y : ℝ => Real.exp (Real.pi * y)) atTop atTop :=
    Real.tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop Real.pi_pos)
  filter_upwards [eventually_gt_atTop (0:ℝ),grow.eventually (eventually_ge_atTop C)] with y py gy
  rw [clock,norm_pow,norm_q]
  simp only [Complex.mul_im,Complex.I_re,zero_mul,Complex.I_im,one_mul,
    Complex.ofReal_re,zero_add]
  have p : Real.exp (-2 * Real.pi * y) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by nlinarith [mul_pos Real.pi_pos py])
  refine (mul_le_mul (pow_le_of_le_one (Real.exp_pos _).le p hr) gy pc.le
    (Real.exp_pos _).le).trans ?_
  rw [← Real.exp_add,show -2 * Real.pi * y + Real.pi * y = -Real.pi * y by ring]

variable {X : Type} [TopologicalSpace X] [Plots X] [CManifold X]
    {J : Type} {l : Filter J} [l.NeBot] {t c : J → ℝ} {r : ℕ} {C : ℝ}

theorem exponential {x : X} {f g : X → ℂ} (hf : HolAt f x) (hg : SmoothAt g x)
    (hz : ∀ᶠ y in 𝓝 x, f y = 0 → g y = 0)
    {ρ : J → X} (hρ : Tendsto ρ l (𝓝 x)) (ht : Tendsto t l atTop)
    (hr : r ≠ 0) (pc : 0 < C)
    (bound : ∀ᶠ j in l, ‖f (ρ j)‖ ≤ ‖clock r (t j)‖ * C)
    (hc : Tendsto c l (𝓝 0)) :
    ∀ᶠ j in l, ‖g (ρ j)‖ ≤ Real.exp (-c j * t j) := by
  have h : Tendsto (fun j => ‖f (ρ j)‖) l (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ?_
      (Eventually.of_forall (fun j => norm_nonneg _)) bound
    simpa using ((clock_zero hr).comp ht).norm.mul_const C
  have z : f x = 0 := norm_eq_zero.mp (tendsto_nhds_unique
    (hf.continuousAt.norm.tendsto.comp hρ) h)
  obtain ⟨N,δ,pδ,Q⟩ := power_at hf z hg hz
  let a := Real.pi / ((N:ℝ)+1)
  have pa : 0 < a := by unfold a; positivity
  have hN : (N:ℝ) * a ≤ Real.pi := by
    have ea : a * ((N:ℝ)+1) = Real.pi := div_mul_cancel₀ _ (by positivity)
    nlinarith
  have small : Tendsto (fun j => Real.exp (-a * t j)) l (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (ht.const_mul_atTop_of_neg (neg_lt_zero.mpr pa))
  filter_upwards [hρ.eventually Q,ht.eventually (eventually_gt_atTop (0:ℝ)),bound,
    h.eventually (gt_mem_nhds zero_lt_one),small.eventually (gt_mem_nhds pδ),
    ht.eventually (clock_exp hr pc),hc.eventually (gt_mem_nhds pa)] with j hj py bj fj dj rj cj
  refine (hj _ (Real.exp_pos _) (le_of_lt dj) ?_).trans (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_right (neg_le_neg (le_of_lt cj)) py.le))
  refine (pow_le_of_le_one (norm_nonneg _) (le_of_lt fj) (by decide : (4:ℕ) ≠ 0)).trans
    ((bj.trans rj).trans ?_)
  rw [← Real.exp_nat_mul,Real.exp_le_exp]
  nlinarith [mul_le_mul_of_nonneg_right hN py.le]

#print axioms clock_exp
#print axioms exponential
end AbsoluteHodge.Bridge.Affine.Pencil.Off
