module
public import Bridge.CuspSNCAxis
public import Bridge.CuspRetraction

/-! The endpoint annihilates the original form wherever at least one
coordinate enters the core. The hypothesis only asks for vanishing of
the restriction to each individual boundary component. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.Disk.Shore.SNC
open OAI.NumberTheory.Transcendence Analytic Form
open Set Filter Metric Topology
open Window
set_option maxHeartbeats 3000000
variable {X : Type} [TopologicalSpace X] [Plots X] [CManifold X] (P : LogPole X) (γ : Form X)
    {I : Type} [Fintype I] {n : ℕ} (e : Chart X (Block I n))

def TangentZero (S : Set X) : Prop :=
  ∀ {m : ℕ} (q : Cn m → X) (x : Cn m), SmoothAt q x → (∀ᶠ y in 𝓝 x, q y ∈ S) →
    γ.eval q x = 0

theorem tangent_of_pull {D : Type} [TopologicalSpace D] [Plots D]
    {f : C(D,X)} (hf : HolEmbedding f)
    (eq : pullGlobal f (fun z => (hf.holAt z).smoothAt) γ = 0) :
    TangentZero γ (range f) := by
  intro m q x hq h
  obtain ⟨a,ha⟩ := h.self_of_nhds
  obtain ⟨U,hU,⟨R⟩⟩ := Compact.exists_retraction hf a
  rw [ha] at hU
  have sm : SmoothAt (R.r ∘ q) x := (R.hol hU).smoothAt.comp hq
  have he : q =ᶠ[𝓝 x] f ∘ (R.r ∘ q) := by
    filter_upwards [h,hq.continuousAt.eventually (U.isOpen.eventually_mem hU)] with y hy hu
    obtain ⟨b,hb⟩ := hy
    simp only [Function.comp_apply,← hb,R.left b (by rwa [hb])]
  rw [γ.eval_congr he,← eval_pullGlobal (f := f) (hg := fun z => (hf.holAt z).smoothAt) sm,eq,eval_zero]

structure Adapted : Prop where
  axis : ∀ x ∈ e.source, P.r x = 0 → ∃ i, (e x).1 i = 0
  vanish : ∀ i, TangentZero γ {x | x ∈ e.source ∧ (e x).1 i = 0}

variable {e} (W : Window (blockMotion I n) e)
theorem finish_zero (A : Adapted P γ e) {u : ℝ} (pu : 0 < u) (hu : u ≤ W.δ)
    {x} (hx : x ∈ W.U) {i} (hi : ‖(e x).1 i‖ < u) :
    ((W.hom pu hu).atTime right_mem_uIcc γ).ZeroAt x := by
  intro m q z eq hq
  subst x
  let g := fun x => deform (blockMotion I n) e u (1,x)
  have hp : Analytic.Tests W.U q z := ⟨hq,hx⟩
  have hg : SmoothAt (g ∘ q) z :=
    ((W.hom pu hu).smoothOn right_mem_uIcc hx).comp hq
  rw [Cylinder.atTime,eval_pull hp,eval_zero]
  refine A.vanish i (g ∘ q) z hg ?_
  have c : ContinuousAt (fun y => (e (q y)).1 i) z :=
    (continuous_apply i).continuousAt.comp
      ((e.continuousAt (W.sub hx)).comp hq.continuousAt).fst
  filter_upwards [hp.eventually,c.norm.eventually (gt_mem_nhds hi)] with y hy ly
  have ht := W.inside (W.moves pu hu right_mem_uIcc hy.mem)
  change (e.symm ((blockMotion I n).move u (1,e (q y)))) ∈ e.source ∧ _
  refine ⟨e.map_target ht,?_⟩
  change (e (e.symm ((blockMotion I n).move u (1,e (q y))))).1 i = 0
  rw [e.right_inv ht]
  exact block_collapse pu ly.le

#print axioms finish_zero
#print axioms tangent_of_pull
end AbsoluteHodge.Bridge.Disk.Shore.SNC
