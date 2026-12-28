module
public import Bridge.OpenLocal

/-! Cut off a closed boundary class in a smooth neighborhood. The one
primitive obtained here works for all subsequent logarithmic cutoffs. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.Disk.Shore.Compact
open OAI.NumberTheory.Transcendence Analytic Form Betti
open Filter Set Topology
open TopologicalSpace (MetrizableSpace)
set_option maxHeartbeats 2000000
variable {X : Type} [TopologicalSpace X] [Plots X]
    {i : ℤ} {B V : Set X} {x : subH ℂ B i}

theorem weight_open [CManifold X] [MetrizableSpace X] (hx : BettiRegular X)
    (hb : BettiRegular B) (hc : IsCompact B) (h : πH ℂ (subVal B) i x = 0) :
    ∃ (γ : Form X) (t : Set X), γ.HasDeg (i-1) ∧ t ∈ 𝓝ˢ B ∧
      ∀ θ : Form X, θ.HasDeg 0 → θ.SupportedIn t →
        (∀ᶠ y in 𝓝ˢ B, θ.EqAt (1 : Form X) y) →
        (-(d θ * γ)).HasDeg i ∧ OpenMatch x (-(d θ * γ)) := by
  obtain ⟨V,op,s,u,β,eu,db,cb,r⟩ := near_records hx hb h
  obtain ⟨γ,W,ow,l,t,dg,cg,rg⟩ := global_primitive hc op s db cb
  refine ⟨γ,W,dg,ow.mem_nhdsSet.mpr l,fun θ ht hs h1 => ?_⟩
  have eq0 : θ * d γ = θ * (0 : Form X) := eq_on_support hs cg
  have eq : -(d θ * γ) = cutForm θ 0 γ := by
    rw [cutForm,d_mul,ht.sign_eq,zpow_zero,one_smul,eq0,mul_zero,add_zero,zero_sub]
  rw [eq]
  let U := {y : X | y ∈ W ∧ ∀ᶠ z in 𝓝 y, θ.EqAt (1 : Form X) z}
  have a : U ⊆ W := fun _ h => h.1
  have b : B ⊆ U := fun y hy => ⟨l hy,eventually_nhdsSet_iff_forall.mp h1 y hy⟩
  have o : IsOpen U := isOpen_iff_mem_nhds.mpr fun _ h =>
    inter_mem (ow.mem_nhds h.1) (eventually_eventually_nhds.mpr h.2)
  let k := a.trans t
  refine ⟨cut_degree (hasDeg_zero i) dg ht,cut_closed (map_zero _),U,o,b,sidePull k i u,
    (sidePull_trans b k u).trans eu,
    fun y hy => (cut_vanish (φ := 0) (cg y hy.1) hy.2).1,?_⟩
  have pf : pullGlobal (subVal U) (fun _ => regAt_subtype_val) θ = 1 := by
    apply pull_one
    apply eventually_nhdsSet_iff_forall.mpr
    rintro _ ⟨z,rfl⟩
    exact z.property.2
  have pβ : pullGlobal (subVal U) (fun _ => regAt_subtype_val) γ =
      pullGlobal (subIncl k) (fun _ => regAt_subtype.mpr regAt_subtype_val) β := by
    have comp := pull_global_comp (f := subIncl a) (g := subVal W) (h := subVal U)
      (fun _ => regAt_subtype.mpr regAt_subtype_val) (fun _ => regAt_subtype_val)
      (fun _ => regAt_subtype_val) (subVal_subIncl a) γ
    rw [← comp,rg]
    exact pull_global_comp (f := subIncl a) (g := subIncl t) (h := subIncl k)
      (fun _ => regAt_subtype.mpr regAt_subtype_val) (fun _ => regAt_subtype.mpr regAt_subtype_val)
      (fun _ => regAt_subtype.mpr regAt_subtype_val) rfl β
  have rc := Records.shrink r (map_zero _) ((map_zero _).trans cb.symm) k
  have closed : d (pullGlobal (subIncl k) (fun _ => regAt_subtype.mpr regAt_subtype_val) β) = 0 := by
    have eqd : d (pullGlobal (subIncl k) (fun _ => regAt_subtype.mpr regAt_subtype_val) β) =
        pullGlobal (subIncl k) (fun _ => regAt_subtype.mpr regAt_subtype_val) (d β) := d_pull β
    rw [eqd,cb,map_zero]
  exact Eq.trans rc (cut_relative i (map_zero _) ((map_zero _).trans closed.symm)
    pβ pf).symm

#print axioms weight_open
end AbsoluteHodge.Bridge.Disk.Shore.Compact
