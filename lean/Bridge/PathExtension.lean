module
public import Bridge.DyadicNearby

/-! Extend relative classes to a pair of open neighborhoods. First lift
the absolute class, then correct the relative lift by a boundary class. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.Affine.Pencil.Walk
open OAI.NumberTheory.Transcendence Betti
open Topology Set Disk.Shore
set_option maxHeartbeats 1500000
variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    {R : Type} [Ring R] {i : ℤ}

theorem extend_emb (hX : BettiRegular X) (hY : BettiRegular Y)
    {f : C(X,Y)} (hf : IsEmbedding f) (x : cohom R X i) :
    ∃ V : Set Y, IsOpen V ∧ ∃ (v : C(X,V)) (b : cohom R V i),
      (subVal V).comp v = f ∧ pullH R v i b = x := by
  let := Tautness.assemblyStep
  let e := hf.toHomeomorph
  obtain ⟨V,op,s,b,hb⟩ := Tautness.extend hY (hX.homeomorph e)
    (pullH R (e.symm : C(↥(range f),X)) i x)
  refine ⟨V,op,(subIncl s).comp (e : C(X,↥(range f))),b,rfl,?_⟩
  rw [pullH_comp_apply,hb,← pullH_comp_apply,
    show (e.symm : C(↥(range f),X)).comp (e : C(X,↥(range f))) = ContinuousMap.id _ from
      ContinuousMap.ext e.symm_apply_apply,pullH_id,LinearMap.id_apply]

theorem lift_in_open (hX : BettiRegular X) (hZ : BettiRegular Z)
    {a : C(X,Y)} {f : C(Y,Z)} (ha : IsEmbedding (f.comp a))
    (x : relCohom R a i) (b : cohom R Z i) (hb : pullH R f i b = πH R a i x) :
    ∃ W : Set Z, IsOpen W ∧ ∃ (g : C(X,W)) (e : f.comp a = (subVal W).comp g)
        (y : subH R W i), πH R (subVal W) i y = b ∧
      relPullH R a (subVal W) f g e i y = x := by
  have zero : pullH R (f.comp a) i b = pullH R (f.comp a) i 0 := by
    rw [pullH_comp_apply,hb,pullH_πH,map_zero]
  obtain ⟨U,op,s,e⟩ := Paired.shrink_eq hZ hX ha zero
  rw [map_zero] at e
  obtain ⟨u,hu⟩ := (exact_πH_pullH R (subVal U) i b).mp e
  let t := toSub (f.comp a) s
  let z := relPullH R a (subVal U) f t rfl i u
  have h : πH R a i (x-z) = 0 := by
    rw [map_sub,sub_eq_zero]
    exact (hb.symm.trans (congrArg (pullH R f i) hu.symm)).trans
      (πH_relPullH R a (subVal U) f t rfl u).symm
  obtain ⟨c,hc⟩ := (exact_δH_πH R a (sub_add_cancel i 1) _).mp h
  obtain ⟨V,ov,v,d,ev,hd⟩ := extend_emb hX hZ ha c
  let W := U ∩ V
  have l : W ⊆ U := inter_subset_left
  have r : W ⊆ V := inter_subset_right
  have mem (j : X) : f (a j) ∈ W :=
    ⟨s (mem_range_self j),DFunLike.congr_fun ev j ▸ (v j).property⟩
  let g : C(X,W) := ⟨fun j => ⟨_,mem j⟩,(f.comp a).continuous.subtype_mk _⟩
  have eg : (subIncl r).comp g = v :=
    ContinuousMap.ext fun j => Subtype.ext (DFunLike.congr_fun ev j).symm
  let p := relPullH R (subVal W) (subVal U) (.id _) (subIncl l) rfl i u
  let q := δH R (subVal W) (sub_add_cancel i 1) (pullH R (subIncl r) _ d)
  refine ⟨W,op.inter ov,g,rfl,p+q,?_,?_⟩
  · rw [map_add,show πH R (subVal W) i q = 0 from πH_δH ..,add_zero]
    exact (πH_relPullH R (subVal W) (subVal U) (.id _) (subIncl l) rfl u).trans
      (by rw [pullH_id,LinearMap.id_apply,hu])
  · have hp : relPullH R a (subVal W) f g rfl i p = z :=
      relPullH_comp_apply R a (subVal W) f g rfl (subVal U) (.id _) (subIncl l) rfl u
    have hq : relPullH R a (subVal W) f g rfl i q = x-z := by
      refine (relPullH_δH R a (subVal W) f g rfl (sub_add_cancel i 1)
        (pullH R (subIncl r) _ d)).trans ?_
      rw [← pullH_comp_apply,eg,hd,hc]
    rw [map_add,hp,hq,add_comm,sub_add_cancel]

theorem extend_pair (hX : BettiRegular X) (hY : BettiRegular Y) (hZ : BettiRegular Z)
    {a : C(X,Y)} {f : C(Y,Z)} (ha : IsEmbedding a) (hf : IsEmbedding f)
    (x : relCohom R a i) :
    ∃ U : Set Z, IsOpen U ∧ ∃ v : C(Y,U), (subVal U).comp v = f ∧
      ∃ W : Set U, IsOpen W ∧ ∃ (g : C(X,W)) (e : v.comp a = (subVal W).comp g)
      (y : subH R W i), relPullH R a (subVal W) v g e i y = x := by
  obtain ⟨U,op,v,b,ev,hb⟩ := extend_emb hY hZ hf (πH R a i x)
  have hv : IsEmbedding v :=
    (IsEmbedding.of_comp_iff (g := Subtype.val) .subtypeVal).mp
      (show IsEmbedding ((subVal U).comp v) by rw [ev];exact hf)
  obtain ⟨W,ow,g,e,y,_,hy⟩ := lift_in_open hX (hZ.isOpen op) (hv.comp ha) x b hb
  exact ⟨U,op,v,ev,W,ow,g,e,y,hy⟩

#print axioms extend_pair
end AbsoluteHodge.Bridge.Affine.Pencil.Walk
