module
public import Bridge.OpenLocal
import OAI.NumberTheory.Transcendence.Geo.Analytic.DrCmpProof

/-! Every Betti class with compact support on the complement of a
compact Betti regular subset has an ambient representative supported
away from that subset. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.Disk.Shore.Compact
open OAI.NumberTheory.Transcendence Analytic Form Betti
open Filter Set Topology
open TopologicalSpace (MetrizableSpace Opens)
set_option maxHeartbeats 2000000
variable {X : Type} [TopologicalSpace X] [Plots X]
    {i : ℤ} {B V : Set X} {x : subH ℂ B i}


theorem records_arbitrary {Y : Type} [TopologicalSpace Y] [Plots Y]
    [CManifold X] [MetrizableSpace X] [CManifold Y] [MetrizableSpace Y]
    (f : C(Y,X)) (hf : ∀ y, SmoothAt f y) (x : relCohom ℂ f i) :
    ∃ (α : Form X) (β : Form Y), α.HasDeg i ∧ β.HasDeg (i-1) ∧ d α = 0 ∧
      pullGlobal f hf α = d β ∧
      (relRestrictSmooth ℂ f hf).H i x = relIntegralClass f hf i α β := by
  let := SmoothResolution.assemblyStep
  let := DrCmp.assemblyStep
  obtain ⟨y,rfl⟩ := (relDrIso f hf i).surjective x
  obtain ⟨z,hz,rfl⟩ := Cx.cl_surj y
  obtain ⟨ha,hb⟩ := (Cx.fiber.cycle_iff z).mp hz
  let a := Cx.fiber.fst z
  let b := Cx.fiber.snd z
  have ca : d (val a) = 0 := (cycle_iff a).mp ha
  have cb : pullGlobal f hf (val a) = d (val b) :=
    congrArg (val (X := Y) (U := ⊤) (i := i)) hb
  refine ⟨val a,val b,hasDeg_val _,hasDeg_val _,ca,cb,?_⟩
  apply (eq_relDrIso_cls_iff ca cb _).mp
  rw [relCls,relTerm,term_val,term_val]
  rfl

theorem records_open [CManifold X] [MetrizableSpace X] (hx : BettiRegular X)
    (hb : BettiRegular B) (x : subH ℂ B i) :
    ∃ (V : Set X) (_ : IsOpen V) (s : B ⊆ V) (u : subH ℂ V i) (α : Form X) (β : Form V),
      sidePull s i u = x ∧ α.HasDeg i ∧ β.HasDeg (i-1) ∧ d α = 0 ∧
      pullGlobal (subVal V) (fun _ => regAt_subtype_val) α = d β ∧ Records u α β := by
  let := SmoothResolution.assemblyStep
  let := DrCmp.assemblyStep
  have id : pullH ℂ (ContinuousMap.id X) i (πH ℂ (subVal B) i x) = πH ℂ (subVal B) i x := by
    rw [pullH_id,LinearMap.id_apply]
  obtain ⟨V,op,g,e,u,_,eu⟩ := Affine.Pencil.Walk.lift_in_open hb hx
    (show Topology.IsEmbedding ((ContinuousMap.id X).comp (subVal B)) from
      Topology.IsEmbedding.subtypeVal) x _ id
  have s : B ⊆ V := fun y hy => by
    have h : y = (g ⟨y,hy⟩).val := DFunLike.congr_fun e (⟨y,hy⟩ : B)
    exact h.symm ▸ (g ⟨y,hy⟩).property
  have eg : g = subIncl s := ContinuousMap.ext fun z => Subtype.ext (DFunLike.congr_fun e z).symm
  have eq : sidePull s i u = x := by subst g; exact eu
  have : CManifold V := cManifold_subtype op
  obtain ⟨α,β,ha,hb,hc,hd,he⟩ := records_arbitrary (subVal V) (fun _ => regAt_subtype_val) u
  exact ⟨V,op,s,u,α,β,eq,ha,hb,hc,hd,he⟩

theorem extend_pair [CManifold X] [T2Space X] (hc : IsCompact B)
    (op : IsOpen V) (s : B ⊆ V) {α : Form X} {β : Form V}
    (da : α.HasDeg i) (db : β.HasDeg (i-1)) (ca : d α = 0)
    (cb : pullGlobal (subVal V) (fun _ => regAt_subtype_val) α = d β) :
    ∃ (γ : Form X) (W : Set X) (_ : IsOpen W) (_ : B ⊆ W) (t : W ⊆ V),
      γ.HasDeg (i-1) ∧ (∀ y ∈ W, (d γ).EqAt α y) ∧
      pullGlobal (subVal W) (fun _ => regAt_subtype_val) γ =
        pullGlobal (subIncl t) (fun _ => regAt_subtype.mpr regAt_subtype_val) β := by
  by_cases hv : V.Nonempty
  swap
  · refine ⟨0,V,op,s,Subset.rfl,hasDeg_zero _,fun y hy => (hv ⟨y,hy⟩).elim,?_⟩
    exact ext_of_eqAt fun y _ => (hv ⟨_,y.property⟩).elim
  obtain ⟨R⟩ := open_retract op hv
  obtain ⟨θ,ht,one,k,sub,hk,hs⟩ := cutoff_form hc (op.mem_nhdsSet.mpr s)
  obtain ⟨γ,φ,dg,_,_,_,eq,loc,_⟩ := R.patch da db
    (isFil_nonpos le_rfl β) ca cb hk.isClosed sub hs ht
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

theorem arbitrary_open [CManifold X] [MetrizableSpace X] (hx : BettiRegular X)
    (hb : BettiRegular B) (hc : IsCompact B) (x : subH ℂ B i) :
    ∃ α : Form X, α.HasDeg i ∧ OpenMatch x α := by
  obtain ⟨V,op,s,u,α,β,eu,da,db,ca,cb,r⟩ := records_open hx hb x
  obtain ⟨γ,W,ow,l,t,dg,cg,rg⟩ := extend_pair hc op s da db ca cb
  refine ⟨α - d γ,da.sub (by simpa using dg.d),by rw [map_sub,ca,d_d,sub_zero],
    W,ow,l,sidePull t i u,(sidePull_trans l t u).trans eu,?_,?_⟩
  · intro y hy
    simpa only [sub_self] using (EqAt.refl α y).sub (cg y hy)
  have rc := Records.shrink r ca cb t
  have comp := pull_global_comp (f := subIncl t) (g := subVal V) (h := subVal W)
    (fun _ => regAt_subtype.mpr regAt_subtype_val) (fun _ => regAt_subtype_val)
    (fun _ => regAt_subtype_val) (subVal_subIncl t) α
  have eq : pullGlobal (subVal W) (fun _ => regAt_subtype_val) α =
      d (pullGlobal (subIncl t) (fun _ => regAt_subtype.mpr regAt_subtype_val) β) := by
    rw [← comp,cb]
    exact (d_pull β).symm
  have shift := shift_relative i ca eq γ
  rw [rg,sub_self] at shift
  exact Eq.trans rc shift.symm

#print axioms arbitrary_open
end AbsoluteHodge.Bridge.Disk.Shore.Compact
