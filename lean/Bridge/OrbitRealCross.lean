module
public import Bridge.OrbitRealAmbient

/-! Pullbacks in the distinguished member of a pencil in a product.
The two incident cycles have equal second coordinate, so it suffices
to check their intersection downstairs. -/
@[expose] public noncomputable section
set_option maxHeartbeats 700000
namespace AbsoluteHodge.Bridge.Disk.Ambient
open AlgebraicGeometry CategoryTheory Limits SFT Set
open OAI.NumberTheory.Transcendence MumfordTate.M Betti

variable {F : Farm} {G : TameFamily F} {T B : Scheme.{0}}
    {X Y Z W P : SFT T} (A : G.Slice Y) (d : Y ⟶ X)
    (h : Y.X ⟶ B) (merge : X.X ⨯ B ⟶ F.X.X)
    (eq : A.p = prod.lift d.hom h ≫ merge)
    {i j : Z ⟶ Y} {k : W ⟶ Y} {u : P ⟶ Z} {v : P ⟶ W}
    {s t : T ⟶ B} (hi : i.hom ≫ h = Z.π ≫ s)
    (hj : j.hom ≫ h = Z.π ≫ t) (hk : k.hom ≫ h = W.π ≫ s)

include eq hi hk in
theorem same (pb : IsPullback u v (i ≫ d) (k ≫ d)) : IsPullback u v i k := by
  refine .mk' ?_ (fun _ _ _ => pb.hom_ext) ?_
  · have : IsClosedImmersion (prod.lift Y.π A.p) := A.closed
    apply Hom.ext
    apply (cancel_mono (prod.lift Y.π A.p)).mp
    apply prod.hom_ext
    · rw [Category.assoc,Category.assoc,prod.lift_fst,(u ≫ i).over,(v ≫ k).over]
    rw [Category.assoc,Category.assoc,prod.lift_snd,eq,← Category.assoc,← Category.assoc]
    apply congrArg (fun f => f ≫ merge)
    apply prod.hom_ext
    · rw [Category.assoc,Category.assoc,prod.lift_fst]
      exact congrArg Hom.hom ((Category.assoc u i d).trans
        (pb.w.trans (Category.assoc v k d).symm))
    · rw [Category.assoc,Category.assoc,prod.lift_snd,comp_hom,comp_hom,Category.assoc,
        Category.assoc,hi,hk,← Category.assoc,← Category.assoc,u.over,v.over]
  · intro D a b e
    have w : a ≫ i ≫ d = b ≫ k ≫ d := by rw [← Category.assoc,e,Category.assoc]
    exact ⟨pb.lift a b w,pb.lift_fst ..,pb.lift_snd ..⟩

include hj hk in
theorem different (hj' : Disjoint (range t) (range s)) :
    Disjoint (range j.hom) (range k.hom) := by
  rw [Set.disjoint_left] at *
  rintro _ ⟨x,rfl⟩ ⟨y,hy⟩
  apply hj' (a := h (j.hom x))
  · exact ⟨Z.π x,by rw [← Scheme.Hom.comp_apply,← hj,Scheme.Hom.comp_apply]⟩
  · exact ⟨W.π y,by rw [← Scheme.Hom.comp_apply,← hk,Scheme.Hom.comp_apply,hy]⟩

theorem onto_from_slice {I : F.X.X.IdealSheafData}
    (a : G.Slice (F.X.closedSub I)) (hp : a.p = (F.X.closedImm I).hom)
    (hr : Injects ratCx F.r I (inc F)) :
    Function.Surjective (pullH ℚ (G.p.an ratCx) F.r) := by
  refine onto_of_injects hr (a.g ratCx) (a.point rfl) (a.homeo rfl) ?_
  apply ContinuousMap.ext
  intro x
  apply Subtype.ext
  change G.p.hom.pt (a.map.pt x.val) = _
  rw [← Scheme.pt.pt_comp]
  exact congrArg (fun f => Scheme.Hom.pt f x.val) hp

end AbsoluteHodge.Bridge.Disk.Ambient
