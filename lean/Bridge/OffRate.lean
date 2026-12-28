module
public import Bridge.OffPower
public import Bridge.OffDecay

/-! A local holomorphic defining equation small to exponential order
forces every smooth function vanishing on its zeros to be rapidly small. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.Affine.Pencil.Off
open OAI.NumberTheory.Transcendence Analytic Filter Topology
set_option maxHeartbeats 1300000
variable {X : Type} [TopologicalSpace X] [Plots X] [CManifold X]
    {J : Type} {l : Filter J} [l.NeBot] {t : J → ℝ} {r : ℕ} {C : ℝ}

theorem rapid {x : X} {f g : X → ℂ} (hf : HolAt f x) (hg : SmoothAt g x)
    (hz : ∀ᶠ y in 𝓝 x, f y = 0 → g y = 0)
    {ρ : J → X} (hρ : Tendsto ρ l (𝓝 x)) (ht : Tendsto t l atTop)
    (hr : r ≠ 0) (pc : 0 < C)
    (bound : ∀ᶠ j in l, ‖f (ρ j)‖ ≤ ‖clock r (t j)‖ * C) (b : ℤ) :
    ∀ᶠ j in l, ‖g (ρ j)‖ ≤ t j ^ b := by
  have h : Tendsto (fun j => ‖f (ρ j)‖) l (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ?_
      (Eventually.of_forall (fun j => norm_nonneg _)) bound
    simpa using ((clock_zero hr).comp ht).norm.mul_const C
  have z : f x = 0 := norm_eq_zero.mp (tendsto_nhds_unique
    (hf.continuousAt.norm.tendsto.comp hρ) h)
  obtain ⟨N,δ,pδ,Q⟩ := power_at hf z hg hz
  let k : ℤ := min b (-1)
  have hk : k < 0 := lt_of_le_of_lt (min_le_right ..) (by decide)
  filter_upwards [hρ.eventually Q,ht.eventually (eventually_ge_atTop (1:ℝ)),bound,
    h.eventually (gt_mem_nhds zero_lt_one),
    ((zzero k hk).comp ht).eventually (gt_mem_nhds pδ),
    ht.eventually (clock_decay hr (k*N) pc)] with j hj py bj fj dj rj
  have pos : 0 < t j := zero_lt_one.trans_le py
  refine (hj (t j ^ k) (by positivity) (le_of_lt dj) ?_).trans
    (zpow_le_zpow_right₀ py (min_le_left ..))
  rw [zpow_mul,zpow_natCast] at rj
  exact (pow_le_of_le_one (norm_nonneg _) (le_of_lt fj) (by decide : (4:ℕ) ≠ 0)).trans
    (bj.trans rj)

#print axioms rapid
end AbsoluteHodge.Bridge.Affine.Pencil.Off
