module
public import Bridge.SeedCornerRel

/-! Join the two poles in each geometric fiber, keeping the
projection to the compactification fixed. -/
@[expose] public noncomputable section
set_option maxHeartbeats 1300000
namespace AbsoluteHodge.Bridge.Affine.Pencil
open AlgebraicGeometry CategoryTheory Limits Set ProjectiveLine SFT Topology
open OAI.NumberTheory.Transcendence MumfordTate.M Betti
open Disk.Layers
open scoped unitInterval
namespace Fiber
variable {A : Type} [CommRing A] (F : Fiber A)

open Disk.Layers.Front (pole pole_join)

def combine (x : F.X.pt F.s) (y : (PSpace (Fin 2)).pt ℂ) : F.total.pt F.s :=
  ⟨(Scheme.pt.prodHomeomorph F.X.X (PSpace (Fin 2))).symm (x.val,y), by
    change (ProjectiveLine.π F.X.X ≫ F.X.π).pt _ = F.s
    rw [Scheme.pt.pt_comp]
    have hx := congrArg Prod.fst
      ((Scheme.pt.prodHomeomorph F.X.X (PSpace (Fin 2))).apply_symm_apply (x.val,y))
    exact (congrArg F.X.π.pt hx).trans x.property⟩

theorem combine_first (x : F.X.pt F.s) (y) :
    (ProjectiveLine.π F.X.X).pt (F.combine x y).val = x.val :=
  congrArg Prod.fst ((Scheme.pt.prodHomeomorph F.X.X (PSpace (Fin 2))).apply_symm_apply (x.val,y))

theorem combine_pole (x : F.X.pt F.s) (i : Fin 2) :
    (F.combine x ((pole i).pt ratCx)).val = (center F.X.X i).pt x.val := by
  apply (Scheme.pt.prodHomeomorph F.X.X (PSpace (Fin 2))).injective
  unfold combine
  rw [Homeomorph.apply_symm_apply]
  change (_,_) = (Scheme.Hom.pt (ProjectiveLine.π F.X.X) _,Scheme.Hom.pt prod.snd _)
  rw [← Scheme.pt.pt_comp _ (ProjectiveLine.π F.X.X),center_π,Scheme.pt.pt_id,
    ← Scheme.pt.pt_comp _ prod.snd,← map_snd (F.X.π ≫ F.u),← Category.assoc,center_map,
    Category.assoc,Scheme.pt.pt_comp,Scheme.pt.pt_comp,
    show (F.X.π ≫ F.u).pt x.val = ratCx from Subsingleton.elim ..]
  rfl

theorem motion : ∃ p : C(F.X.pt F.s × I,F.total.pt F.s),
    (∀ x, p (x,0) = F.atZero.an F.s x) ∧
    (∀ x, p (x,1) ∈ F.aside) ∧ ∀ x ∈ F.bdry, ∀ t, p (x,t) ∈ F.aside := by
  obtain ⟨q⟩ := pole_join
  let p : C(F.X.pt F.s × I,F.total.pt F.s) :=
    ⟨fun z => F.combine z.1 (q z.2),
      ((Scheme.pt.prodHomeomorph F.X.X (PSpace (Fin 2))).symm.continuous.comp
        ((continuous_subtype_val.comp continuous_fst).prodMk (q.continuous.comp
          continuous_snd))).subtype_mk _⟩
  refine ⟨p,fun x => Subtype.ext ?_,fun x h => ?_,fun x hx t h => ?_⟩
  · change (F.combine x (q 0)).val = _
    rw [q.source,combine_pole]
    rfl
  · have a : (F.combine x (q 1)).val.support ∈ chart F.X.X 0 := h.2
    erw [q.target,combine_pole,center_pt,support_mkPt_iff one_ne_zero] at a
    exact not_isUnit_zero a
  · have a : (ProjectiveLine.π F.X.X) (F.combine x (q t)).val.support ∈ F.U := h.1
    erw [← Scheme.pt.support_pt,combine_first] at a
    exact hx a

#print axioms motion
end Fiber
end AbsoluteHodge.Bridge.Affine.Pencil
