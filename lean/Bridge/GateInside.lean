module
public import Bridge.GateCylinder

/-! Transfer the transverse intersection and disjointness to the
specified smooth member. All maps are over the coefficient base. -/
@[expose] public noncomputable section
set_option maxHeartbeats 1800000
namespace AbsoluteHodge.Bridge.Affine.Pencil.Gate
open AlgebraicGeometry CategoryTheory Limits SFT Set Scheme.IdealSheafData Filter
open OAI.NumberTheory.Transcendence MumfordTate.M WeakLefschetz IteratedPeriods
open Disk.Layers
variable {K : Type} [Field K]
variable {S : Scheme.{0}} {Z W X Y A P : SFT S}
    {z : Z ⟶ X} {w : W ⟶ X} {u : P ⟶ Z} {v : P ⟶ W}
    {p q : X ⟶ A} {c : Y ⟶ A} {i j : Z ⟶ Y} {k : W ⟶ Y}

theorem inside [Mono c] [Mono p] (pb : IsPullback u v z w)
    (hi : i ≫ c = z ≫ p) (hk : k ≫ c = w ≫ p) :
    IsPullback u v i k := by
  refine .mk' ?_ (fun _ _ _ => pb.hom_ext) ?_
  · apply (cancel_mono c).mp
    rw [Category.assoc,Category.assoc,hi,hk,← Category.assoc,pb.w,Category.assoc]
  · intro D a b e
    have f : a ≫ z = b ≫ w := by
      apply (cancel_mono p).mp
      rw [Category.assoc,Category.assoc,← hi,← hk,← Category.assoc,e,Category.assoc]
    exact ⟨pb.lift a b f,pb.lift_fst ..,pb.lift_snd ..⟩

theorem outside (dis : Disjoint (range p.hom) (range q.hom))
    (hj : j ≫ c = z ≫ q) (hk : k ≫ c = w ≫ p) :
    Disjoint (range j.hom) (range k.hom) := by
  apply Set.disjoint_left.mpr
  rintro _ ⟨x,rfl⟩ ⟨y,hy⟩
  refine Set.disjoint_left.mp dis (show c.hom (j.hom x) ∈ range p.hom from ?_) ?_
  · refine ⟨w.hom y,?_⟩
    change (w ≫ p).hom y = _
    rw [← hk,SFT.comp_hom,Scheme.Hom.comp_apply,hy]
  · exact ⟨z.hom x,congrArg (fun l : Z ⟶ A => l.hom x) hj.symm⟩

theorem level_inside [IsClosedImmersion c.hom] {g : A.X.Raw}
    (cut : Scheme.Hom.IsHypersurface c.hom g)
    (z : Z ⟶ X) (p : X ⟶ A) (eq : (z.hom ≫ p.hom).rawMap g = 0) :
    ∃ i : Z ⟶ Y, i ≫ c = z ≫ p := by
  have h : c.hom.ker ≤ (z ≫ p).hom.ker := (cut.le_ker_iff _).mpr eq
  exact ⟨⟨IsClosedImmersion.lift _ _ h,by
    rw [← c.over,IsClosedImmersion.lift_fac_assoc,(z ≫ p).over]⟩,Hom.ext (IsClosedImmersion.lift_fac ..)⟩

#print axioms inside
#print axioms outside
#print axioms level_inside
end AbsoluteHodge.Bridge.Affine.Pencil.Gate
