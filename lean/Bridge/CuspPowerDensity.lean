module
public import Bridge.CuspPowerDetector
public import Bridge.CuspPowerLipschitz
public import Bridge.CuspEnergyCompact

/-! Quantitative form of the ambient vanishing estimate, using the
local holomorphic equations and a single fixed smooth density. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.Disk.Shore
open OAI.NumberTheory.Transcendence Analytic Kahler Form Module Filter Topology Set
open scoped ComplexOrder ContDiff
set_option maxHeartbeats 2900000
variable {X : Type} [TopologicalSpace X] [Plots X] [CManifold X] (τ : KForm X)
    (α : Form X) (P : LogPole X)

theorem density_power_at (hp : HasEquation P.r)
    (hv : ∀ y, P.r y = 0 → α.ZeroAt y) (x : X) (hx : P.r x = 0) :
    ∃ (N : ℕ) (δ : ℝ), 0 < δ ∧ ∀ᶠ y in 𝓝 x, ∀ u : ℝ, 0 < u → u ≤ δ →
      P.r y ≤ u^N → BoundedAt τ α u y := by
  obtain ⟨n,e,he⟩ := CManifold.exists_dim x
  obtain ⟨b,hb⟩ := exists_paired (Cn n)
  obtain ⟨f,hf⟩ := hp x hx
  have ht := e.map_source he
  have h' := hf
  rw [← e.left_inv he] at h'
  have H := (e.symm.continuousAt ht).eventually h'
  have hd : ∀ᶠ z in 𝓝 (e x), DifferentiableAt ℂ (f ∘ e.symm) z := by
    filter_upwards [e.open_target.eventually_mem ht,H] with z hz h
    exact (h.1.comp (e.symm_regAt hz)).analyticAt.differentiableAt
  have h0 : (f ∘ e.symm) (e x) = 0 := by
    rw [Function.comp_apply,e.left_inv he]
    exact hf.self_of_nhds.2.1.mpr hx
  have zero : ∀ᶠ z in 𝓝 (e x), (f ∘ e.symm) z = 0 → localDensity τ α e b z = 0 := by
    filter_upwards [e.open_target.eventually_mem ht,H] with z hz h
    intro ez
    have p := (zeroAt_chart e (e.map_target hz)).mp (hv _ (h.2.1.mp ez))
    rw [e.right_inv hz] at p
    rw [localDensity,p,map_zero]
  have smooth : ContDiffOn ℝ ∞ (localDensity τ α e b) e.target :=
    density_smooth (smooth_chart e τ.form) (fun _ => τ.positive e)
      b (smooth_chart e α) (smooth_chart e α)
  have vol : 0 < (localDensity τ 1 e b (e x)).re := (volumeDensity_pos τ e b hb ht).1
  have low := half_pos vol
  obtain ⟨N,δ,pδ,Q⟩ := power_control hd h0
    ((smooth.contDiffAt (e.open_target.mem_nhds ht)).of_le (by simp)) zero low
  have c : ContinuousAt (fun z => (localDensity τ 1 e b z).re) (e x) :=
    Complex.continuous_re.continuousAt.comp
      ((localDensity_continuous τ 1 e b).continuousAt (e.open_target.mem_nhds ht))
  refine ⟨N,δ,pδ,?_⟩
  filter_upwards [e.open_source.eventually_mem he,hf,(e.continuousAt he).eventually Q,
    (e.continuousAt he).eventually (c.eventually (lt_mem_nhds (half_lt_self vol)))]
    with y hy fy qy cy
  intro u pu ud hu
  have eq : ‖(f ∘ e.symm) (e y)‖^4 ≤ u^N := by
    rw [Function.comp_apply,e.left_inv hy]
    exact fy.2.2.trans hu
  refine ⟨n,e,b,hb,hy,?_,?_⟩
  · simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
    exact (Complex.re_le_norm _).trans ((qy u pu ud eq).trans
      (mul_le_mul_of_nonneg_left cy.le pu.le))
  · have hα := (localDensity_nonneg τ α e b hb (e.map_source hy)).2
    have h₁ := (localDensity_nonneg τ 1 e b hb (e.map_source hy)).2
    simp only [Complex.zero_im] at hα h₁
    rw [← hα,Complex.mul_im,← h₁,Complex.ofReal_im,mul_zero,zero_mul,zero_add]

#print axioms density_power_at
end AbsoluteHodge.Bridge.Disk.Shore
