module
public import Bridge.OpenCrush
public import Bridge.OpenNeighborhood

/-! Pullback along a compression fixes an ambient form vanishing on
the region of motion and turns vanishing after restriction into actual
vanishing on a neighborhood. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.Disk.Shore.Compact.Axis
open Filter Topology Set
open OAI.NumberTheory.Transcendence Analytic Form
set_option maxHeartbeats 1000000
variable {Y ι Z : Type} [TopologicalSpace Y] [Plots Y] [TopologicalSpace Z] [Plots Z]
    {B : ι → Set Y} {V : Set Y} {f : Y → Y}

abbrev Preserves.map (h : Preserves B V f) : C(Y,Y) :=
  ⟨f,continuous_iff_continuousAt.mpr fun z => (h.sm z).continuousAt⟩

theorem Preserves.fixes (h : Preserves B V f) {α : Form Y} (z : ∀ y ∈ V, α.ZeroAt y) :
    pullGlobal h.map h.sm α = α := by
  apply ext_of_eqAt
  intro y _
  by_cases hy : y ∈ V
  · exact (pull_global_zero (f := h.map) h.sm (y := y) (z _ (h.stay hy))).trans (z y hy).symm
  · intro n w t e hw
    have eq : f ∘ w =ᶠ[𝓝 t] w := by
      have ev := h.outside y hy
      rw [← e] at ev
      exact ev.comp_tendsto hw.continuousAt.tendsto
    erw [eval_pullGlobal hw]
    exact α.eval_congr eq

theorem pull_zero_on_range {e : C(Z,Y)} (he : HolEmbedding e)
    {g : C(Y,Y)} (hg : ∀ z, SmoothAt g z) {β : Form Y}
    (hz : pullGlobal e (fun z => (he.holAt z).smoothAt) β = 0)
    {y : Y} (hit : ∀ᶠ v in 𝓝 y, g v ∈ range e) :
    (pullGlobal g hg β).ZeroAt y := by
  have : Nonempty Z := ⟨hit.self_of_nhds.choose⟩
  intro n w t v hw
  have u : SmoothAt (g ∘ w) t := (hg _).comp hw
  let l := Function.invFun e ∘ g ∘ w
  have eq : e ∘ l =ᶠ[𝓝 t] g ∘ w := by
    rw [← v] at hit
    filter_upwards [hw.continuousAt.eventually hit] with a ha using Function.invFun_eq ha
  have sm : SmoothAt l t := he.regAt_comp_iff.mp (u.congr eq.symm)
  have b := congrArg (fun a : Form Z => a.eval l t) hz
  rw [eval_pullGlobal sm,eval_zero,β.eval_congr eq] at b
  erw [eval_pullGlobal hw,b,eval_zero]

theorem pull_zero_near_range {e : C(Z,Y)} (he : HolEmbedding e)
    {g : C(Y,Y)} (hg : ∀ z, SmoothAt g z) {β : Form Y}
    (hz : pullGlobal e (fun z => (he.holAt z).smoothAt) β = 0)
    (hit : ∀ z ∈ range e, ∀ᶠ v in 𝓝 z, g v ∈ range e) :
    ∀ᶠ y in 𝓝ˢ (range e), (pullGlobal g hg β).ZeroAt y :=
  eventually_nhdsSet_iff_forall.mpr fun z hz' =>
    (eventually_eventually_nhds.mpr (hit z hz')).mono fun _ h => pull_zero_on_range he hg hz h

#print axioms pull_zero_near_range
#print axioms Preserves.fixes
end AbsoluteHodge.Bridge.Disk.Shore.Compact.Axis
