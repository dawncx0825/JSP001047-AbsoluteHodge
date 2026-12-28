module

public import OAI.NumberTheory.Transcendence.Geo.Analytic.FormHomotopy
public import OAI.NumberTheory.Transcendence.Geo.Analytic.FormChart

/-! For a homotopy fixing a point, the primitive operator vanishes
there as a full ambient covector. A vanishing germ remains a vanishing
germ, even when the homotopy is not stationary off the boundary. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.Disk.Shore.Compact
open OAI.NumberTheory.Transcendence Analytic Form
open Filter Topology Set
open TopologicalSpace (Opens)
set_option maxHeartbeats 1800000
variable {X : Type} [TopologicalSpace X] [Plots X]
    {U : Opens X} {F : ℝ × X → X} {x : X} (H : Cylinder U ⊤ 0 1 F)

theorem fixed_K [CManifold X] (α : Form X) (hx : x ∈ U)
    (fix : ∀ t, F (t,x) = x) : (H.K α).ZeroAt x := by
  obtain ⟨n,e,he⟩ := CManifold.exists_dim x
  intro m q s hs hq
  have hp : Tests U q s := ⟨hq,hs.symm ▸ hx⟩
  rw [eval_zero,H.eval_K α hp,Ext.transgress]
  refine (intervalIntegral.integral_congr (g := fun _ => 0) ?_).trans
    intervalIntegral.integral_zero
  intro t ht
  let g := F ∘ Prod.map id q
  have hconst : ∀ t, g (t,s) = x := fun u => by
    change F (u,q s) = x
    rw [hs,fix]
  have hsource : g (t,s) ∈ e.source := by rw [hconst]; exact he
  have hsm : SmoothAt g (t,s) := (H.tests hp ht).smoothAt
  have hg := ((e.smoothAt hsource).comp hsm).differentiableAt
  have hd := hg.hasFDerivAt.comp (f := fun u => (u,s)) t (hasFDerivAt_prodMk_left t s)
  have hc : (e ∘ g) ∘ (fun u => (u,s)) =ᶠ[𝓝 t] fun _ => e x :=
    .of_forall fun u => congrArg e (hconst u)
  have h0 : fderiv ℝ (e ∘ g) (t,s) (1,0) = 0 :=
    DFunLike.congr_fun (hd.unique ((hasFDerivAt_const (e x) t).congr_of_eventuallyEq hc)) 1
  change Ext.coeffDt (α.eval g (t,s)) = 0
  rw [α.eval_of_chart e hsource hsm]
  simp [Ext.coeffDt,Ext.contract_pull,h0]

theorem zero_K_germ {α : Form X} (hx : x ∈ U)
    (fix : ∀ t, F (t,x) = x) (hα : ∀ᶠ y in 𝓝 x, α.ZeroAt y) :
    ∀ᶠ y in 𝓝 x, (H.K α).ZeroAt y := by
  have all : ∀ᶠ y in 𝓝 x, ∀ t ∈ uIcc (0:ℝ) 1, α.ZeroAt (F (t,y)) := by
    refine eventually_on_fiber (P := fun z => α.ZeroAt (F z)) isCompact_uIcc
      (fun t ht => (H ht hx).smoothAt.continuousAt.tendsto.eventually ?_)
    rw [fix]
    exact hα
  filter_upwards [all,U.isOpen.eventually_mem hx] with y hy hu
  intro m q s hs hq
  rw [eval_zero,H.eval_K α (show Tests U q s from ⟨hq,hs.symm ▸ hu⟩),Ext.transgress]
  refine (intervalIntegral.integral_congr (g := fun _ => 0) ?_).trans
    intervalIntegral.integral_zero
  intro t ht
  have hv : α.ZeroAt ((F ∘ Prod.map id q) (t,s)) := by
    change α.ZeroAt (F (t,q s))
    rw [hs]
    exact hy t ht
  exact (congrArg Ext.coeffDt hv.eval_eq_zero).trans (map_zero _)

#print axioms fixed_K
#print axioms zero_K_germ
end AbsoluteHodge.Bridge.Disk.Shore.Compact
