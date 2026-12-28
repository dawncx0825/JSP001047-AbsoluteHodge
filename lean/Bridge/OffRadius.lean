module
public import Bridge.CuspLogSupport

/-! The two constant regions of a logarithmic cutoff, and uniform
localization near intersections of finitely many zero sets. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.Disk.Shore.Weights
open OAI.NumberTheory.Transcendence Analytic Form
open Set Filter Topology
set_option maxHeartbeats 1150000
variable {X : Type} [TopologicalSpace X] [Plots X] [CManifold X]
    (p : LogPole X) {R ε : ℝ} (L : LogProfile R ε) {x : X}

theorem outer_d (h : R < p.r x) : (d (p.g L)).ZeroAt x := by
  have e : ∀ᶠ y in 𝓝 x, (p.g L).EqAt (1 : Form X) y :=
    (p.continuous.continuousAt.eventually (lt_mem_nhds h)).mono
      fun _ hy => p.g_outer L (le_of_lt hy)
  simpa only [d_one] using eqAt_d e trivial trivial

theorem inner_d (h : p.r x < L.δ) : (d (p.g L)).ZeroAt x := by
  have e : ∀ᶠ y in 𝓝 x, (p.g L).ZeroAt y :=
    (p.continuous.continuousAt.eventually (gt_mem_nhds h)).mono
      fun _ hy => p.g_support L (le_of_lt hy)
  simpa only [map_zero] using eqAt_d e trivial trivial

variable {ι : Type} (P : ι → LogPole X) {B : ι → Set X}
    (hp : ∀ i x, (P i).r x = 0 ↔ x ∈ B i)

include hp in
theorem outside_axes {K : Set X} (hc : IsCompact K) (a : Finset ι)
    (dis : ∀ x ∈ K, ¬ ∀ i ∈ a, x ∈ B i) :
    ∀ᶠ R : ℝ in 𝓝 0, ∀ x ∈ K, ∃ i ∈ a, R < (P i).r x := by
  refine hc.eventually_forall_of_forall_eventually (P := fun R x => ∃ i ∈ a, R < (P i).r x) ?_
  intro x hx
  obtain ⟨i,hni⟩ := not_forall.mp (dis x hx)
  obtain ⟨hi,hn⟩ := not_forall.mp hni
  have h : 0 < (P i).r x := ((P i).nn x).lt_of_ne fun e => hn ((hp i x).mp e.symm)
  have b : ∀ᶠ z : ℝ × X in 𝓝 (0,x), z.1 < (P i).r z.2 :=
    continuous_fst.continuousAt.eventually_lt
      ((P i).continuous.comp continuous_snd).continuousAt h
  exact b.mono fun z hz => ⟨i,hi,hz⟩

#print axioms outer_d
#print axioms inner_d
#print axioms outside_axes
end AbsoluteHodge.Bridge.Disk.Shore.Weights
