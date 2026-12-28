module
public import Bridge.OrbitRealTubeDetect
/-! Pass local moves of a pair to its closed part, then contract
over any convex cap. The closed part need not be a constant family. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.Affine.Pencil.Kernel
open Filter Set Topology
open OAI.NumberTheory.Transcendence Betti Betti.Support Disk.Nearby
set_option maxHeartbeats 950000
variable {X Y Z S : Type} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace Z] [TopologicalSpace S]

theorem move_closed {q : Y → S} {D : Set Y} {x : D} (h : CanMove q D x.val) :
    CanMove (fun z : D => q z.val) ∅ x := by
  classical
  obtain ⟨N,hN,g,cg,hg⟩ := h
  let i : D × S → Y × S := fun p => (p.1.val,p.2)
  have ci : Continuous i := (continuous_subtype_val.comp continuous_fst).prodMk continuous_snd
  let l (p : D × S) : D := if h : g (i p) ∈ D then ⟨_,h⟩ else x
  have e (p : D × S) (hp : p ∈ i ⁻¹' N) : (l p).val = g (i p) := by
    have m := (hg _ hp).2.1.mpr p.1.property
    simp [l,m]
  refine ⟨i ⁻¹' N,(ci.continuousAt (x := (x,q x.val))).preimage_mem_nhds hN,l,?_,?_⟩
  · exact IsEmbedding.subtypeVal.isInducing.continuousOn_iff.mpr
      ((cg.comp ci.continuousOn (mapsTo_preimage ..)).congr e)
  · intro p hp
    have k := hg _ hp
    refine ⟨?_,Iff.rfl,fun a => Subtype.ext ((e p hp).trans (k.2.2 a))⟩
    change q (l p).val = _
    rw [e p hp]
    exact k.1

variable [T2Space X] {U : Set ℂ} {p : X → U} {i : X → Y} {q : Y → S} {t : U → S}
    {a : C(Z,X)} {w : U}

theorem cap (cv : Convex ℝ U) (sq : TopCart i p q t) (pr : IsProperMap q)
    (move : ∀ x, CanMove q ∅ (i x))
    (emb : IsEmbedding a) (im : range a = p ⁻¹' {w}) (j : ℤ) :
    Function.Bijective (pullH ℚ a j) := by
  let f : C(X,U) := ⟨p,sq.continuous_g⟩
  refine CanMove.bijective_pull_fiber ℚ f (sq.flip.isProperMap_f pr)
    (ExhaustiblyCollapses.convex cv w) ?_ a emb im j
  exact fun x => ((move x).pullback sq.continuous_q sq.comm sq.isEmbedding sq.lift).empty

theorem cap_closed {D : Set Y} (cv : Convex ℝ U)
    (comm : ∀ x, q (i x) = t (p x)) (emb : IsEmbedding (fun x => (i x,p x)))
    (val : ∀ x, i x ∈ D) (lift : ∀ y ∈ D, ∀ b, q y = t b → ∃ x, i x = y ∧ p x = b)
    (pr : IsProperMap q) (ct : Continuous t) (closed : IsClosed D)
    (move : ∀ x, CanMove q D (i x)) (ea : IsEmbedding a) (im : range a = p ⁻¹' {w}) (j : ℤ) :
    Function.Bijective (pullH ℚ a j) := by
  let k : X → D := fun x => ⟨_,val x⟩
  have hk : TopCart k p (fun y : D => q y.val) t := by
    refine ⟨comm,?_,?_,pr.continuous.comp continuous_subtype_val,ct⟩
    · exact IsEmbedding.of_comp ((emb.continuous.fst.subtype_mk val).prodMk emb.continuous.snd)
        ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd) emb
    · intro y b h
      obtain ⟨x,hx,e⟩ := lift _ y.property b h
      exact ⟨x,Subtype.ext hx,e⟩
  exact cap cv hk (pr.comp closed.isClosedEmbedding_subtypeVal.isProperMap)
    (fun x => move_closed (move x)) ea im j

#print axioms move_closed
#print axioms cap_closed
end AbsoluteHodge.Bridge.Affine.Pencil.Kernel
