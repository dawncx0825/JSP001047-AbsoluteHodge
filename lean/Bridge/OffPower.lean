module
public import Bridge.CuspPowerLipschitz
public import Bridge.CuspPowerDensity

/-! Scalar power control on complex manifolds at a single point. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.Affine.Pencil.Off
open OAI.NumberTheory.Transcendence Analytic Filter Topology
open Disk.Shore
set_option maxHeartbeats 1450000
variable {X : Type} [TopologicalSpace X] [Plots X] [CManifold X]

theorem power_at {x : X} {f g : X → ℂ} (hf : HolAt f x) (h0 : f x = 0)
    (hg : SmoothAt g x) (hz : ∀ᶠ y in 𝓝 x, f y = 0 → g y = 0) :
    ∃ (N : ℕ) (δ : ℝ), 0 < δ ∧ ∀ᶠ y in 𝓝 x, ∀ u : ℝ, 0 < u → u ≤ δ →
      ‖f y‖^4 ≤ u^N → ‖g y‖ ≤ u := by
  obtain ⟨n,e,he⟩ := CManifold.exists_dim x
  have ht := e.map_source he
  have h' := hf.eventually.and hz
  rw [← e.left_inv he] at h'
  have H := (e.symm.continuousAt ht).eventually h'
  have hd : ∀ᶠ z in 𝓝 (e x), DifferentiableAt ℂ (f ∘ e.symm) z := by
    filter_upwards [e.open_target.eventually_mem ht,H] with z hz h
    exact (h.1.comp (e.symm_regAt hz)).analyticAt.differentiableAt
  have sm : ContDiffAt ℝ 1 (g ∘ e.symm) (e x) := by
    have hs : SmoothAt g (e.symm (e x)) := by rw [e.left_inv he]; exact hg
    exact (hs.comp (e.symm_regAt ht).smoothAt).contDiffAt.of_le (by simp)
  have zero : ∀ᶠ z in 𝓝 (e x), (f ∘ e.symm) z = 0 → (g ∘ e.symm) z = 0 :=
    H.mono fun _ h => h.2
  obtain ⟨N,δ,pδ,Q⟩ := power_control hd (by rw [Function.comp_apply,e.left_inv he,h0])
    sm zero (show (0:ℝ) < 1 by norm_num)
  refine ⟨N,δ,pδ,?_⟩
  filter_upwards [e.open_source.eventually_mem he,(e.continuousAt he).eventually Q]
    with y hy qy
  simpa only [Function.comp_apply,e.left_inv hy,mul_one] using qy

#print axioms power_at
end AbsoluteHodge.Bridge.Affine.Pencil.Off
