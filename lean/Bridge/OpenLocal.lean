module
public import Bridge.OpenMatch
public import Bridge.CuspWeightForms
public import Bridge.CuspLocalPatch
public import Bridge.PathExtension

/-! The first step below pure weight only uses tautness of ordinary
cohomology on the possibly singular boundary. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.Disk.Shore.Compact
open OAI.NumberTheory.Transcendence Analytic Form Betti
open Filter Set Topology
open TopologicalSpace (MetrizableSpace Opens)
set_option maxHeartbeats 2000000
variable {X : Type} [TopologicalSpace X] [Plots X]
    {i : ℤ} {B V : Set X} {x : subH ℂ B i}

theorem near_records [CManifold X] [MetrizableSpace X] (hx : BettiRegular X)
    (hb : BettiRegular B) (h : πH ℂ (subVal B) i x = 0) :
    ∃ (V : Set X) (_ : IsOpen V) (s : B ⊆ V) (u : subH ℂ V i) (β : Form V),
      sidePull s i u = x ∧ β.HasDeg (i-1) ∧ d β = 0 ∧ Records u 0 β := by
  let := Tautness.assemblyStep
  obtain ⟨y,hy⟩ := (exact_δH_πH ℂ (subVal B) (sub_add_cancel i 1) x).mp h
  obtain ⟨V,op,s,v,hv⟩ := Tautness.extend hx hb y
  have : CManifold V := cManifold_subtype op
  let u := δH ℂ (subVal V) (sub_add_cancel i 1) v
  have pi : πH ℂ (subVal V) i u = 0 := πH_δH ..
  obtain ⟨β,db,c,e⟩ := lower_forms (f := subVal V) (fun _ => regAt_subtype_val) pi
  refine ⟨V,op,s,u,β,?_,db,c,e⟩
  exact (relPullH_δH ℂ (subVal B) (subVal V) (.id _) (subIncl s) rfl
    (sub_add_cancel i 1) v).trans (by rw [hv,hy])

theorem open_retract (op : IsOpen V) (hv : V.Nonempty) :
    Nonempty (Retraction (subVal V) (⟨V,op⟩ : Opens X)) := by
  let e := Chart.subtype V hv
  have a (y : X) (h : y ∈ V) : y ∈ e.target := by
    change y ∈ interior V
    rw [op.interior_eq]
    exact h
  refine ⟨⟨e.symm,fun y h => e.symm_regAt (a _ h),fun z h => e.left_inv (a _ h),
    Prod.snd,fun _ _ _ _ => ⟨regAt_snd,trivial⟩,?_,fun _ _ => rfl,fun _ _ _ => rfl⟩⟩
  exact fun y h => (e.right_inv (a y h)).symm

theorem global_primitive [CManifold X] [T2Space X] (hc : IsCompact B)
    (op : IsOpen V) (s : B ⊆ V) {β : Form V} (db : β.HasDeg (i-1)) (cb : d β = 0) :
    ∃ (γ : Form X) (W : Set X) (_ : IsOpen W) (_ : B ⊆ W) (t : W ⊆ V),
      γ.HasDeg (i-1) ∧ (∀ y ∈ W, (d γ).ZeroAt y) ∧
      pullGlobal (subVal W) (fun _ => regAt_subtype_val) γ =
        pullGlobal (subIncl t) (fun _ => regAt_subtype.mpr regAt_subtype_val) β := by
  by_cases hv : V.Nonempty
  swap
  · refine ⟨0,V,op,s,Subset.rfl,hasDeg_zero _,fun y hy => (hv ⟨y,hy⟩).elim,?_⟩
    exact ext_of_eqAt fun y _ => (hv ⟨_,y.property⟩).elim
  obtain ⟨R⟩ := open_retract op hv
  obtain ⟨θ,ht,one,k,sub,hk,hs⟩ := cutoff_form hc (op.mem_nhdsSet.mpr s)
  have e : pullGlobal (subVal V) (fun _ => regAt_subtype_val) 0 = d β :=
    (map_zero _).trans cb.symm
  obtain ⟨γ,φ,dg,_,_,_,eq,loc,_⟩ := R.patch (hasDeg_zero i) db
    (isFil_nonpos le_rfl β) (map_zero _) e hk.isClosed sub hs ht
  let W := {y : X | y ∈ V ∧ ∀ᶠ z in 𝓝 y, θ.EqAt (1 : Form X) z}
  have t : W ⊆ V := fun _ h => h.1
  have ow : IsOpen W := isOpen_iff_mem_nhds.mpr fun _ h =>
    inter_mem (op.mem_nhds h.1) (eventually_eventually_nhds.mpr h.2)
  refine ⟨γ,W,ow,fun y hy => ⟨s hy,eventually_nhdsSet_iff_forall.mp one y hy⟩,
    t,dg,fun y hy => loc y hy.1 hy.2,?_⟩
  have h1 : pullGlobal (subVal W) (fun _ => regAt_subtype_val) θ = 1 := by
    apply pull_one
    apply eventually_nhdsSet_iff_forall.mpr
    rintro _ ⟨z,rfl⟩
    exact z.property.2
  have comp (a : Form X) :
      pullGlobal (subIncl t) (fun _ => regAt_subtype.mpr regAt_subtype_val)
        (pullGlobal (subVal V) (fun _ => regAt_subtype_val) a) =
          pullGlobal (subVal W) (fun _ => regAt_subtype_val) a :=
    pull_global_comp (fun _ => regAt_subtype.mpr regAt_subtype_val)
      (fun _ => regAt_subtype_val) (fun _ => regAt_subtype_val) (subVal_subIncl t) a
  rw [← comp,eq,map_mul,comp,h1,one_mul]

#print axioms near_records
#print axioms global_primitive
end AbsoluteHodge.Bridge.Disk.Shore.Compact
