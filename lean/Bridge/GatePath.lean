module
public import Bridge.GateInside
public import Bridge.OrbitRealMarkers

/-! The two levels are homotopic over every complex point of the
base, independently of the member in which we detect them. -/
@[expose] public noncomputable section
set_option maxHeartbeats 1800000
namespace AbsoluteHodge.Bridge.Affine.Pencil.Gate
open AlgebraicGeometry CategoryTheory Limits SFT Set Scheme.IdealSheafData Filter
open OAI.NumberTheory.Transcendence MumfordTate.M WeakLefschetz IteratedPeriods
open Disk.Layers

open ProjectiveLine
open scoped unitInterval
variable {R : Type} [CommRing R] (X : SchFT R)

def levelOne : X ⟶ Pencil.extendX X :=
  ⟨oneS X.X,by change _ ≫ ProjectiveLine.π X.X ≫ X.π = _;rw [← Category.assoc,oneS,mk_π,Category.id_comp]⟩
def levelTwo : X ⟶ Pencil.extendX X :=
  ⟨twoS X.X,by change _ ≫ ProjectiveLine.π X.X ≫ X.π = _;rw [← Category.assoc,twoS,mk_π,Category.id_comp]⟩

instance level_closed : IsClosedImmersion (levelOne X).hom := by
  have : IsClosedImmersion (oneS X.X ≫ ProjectiveLine.π X.X) := by
    rw [oneS,mk_π];infer_instance
  exact IsClosedImmersion.of_comp (oneS X.X) (ProjectiveLine.π X.X)


theorem oneLevel (q : X.X ⟶ Sp ℚ) :
    prod.lift (𝟙 X.X) (q ≫ a₁) = oneS X.X := by
  apply ProjectiveLine.hom_ext
  · rw [oneS,mk_π,ProjectiveLine.π,prod.lift_fst]
  · rw [prod.lift_snd,a₁,← Category.assoc,oneS,comp_mk,map_one,
      ← map_snd q,← Category.assoc (oneS X.X)]
    simp [oneS,mk_map]

theorem twoLevel (q : X.X ⟶ Sp ℚ) :
    prod.lift (𝟙 X.X) (q ≫ a₂) = twoS X.X := by
  apply ProjectiveLine.hom_ext
  · rw [twoS,mk_π,ProjectiveLine.π,prod.lift_fst]
  · rw [prod.lift_snd,a₂,← Category.assoc,twoS,comp_mk,map_add,map_one,
      ← map_snd q,← Category.assoc (twoS X.X)]
    simp [twoS,mk_map]

theorem levels_join [Algebra ℚ R] (s : (Sp R).pt ℂ) :
    ((levelOne X).an s).Homotopic ((levelTwo X).an s) := by
  let q := X.π ≫ Sp.map (algebraMap ℚ R)
  let e := Scheme.pt.prodHomeomorph X.X (PSpace (Fin 2))
  have read (x : X.pt s) : q.pt x.val = ratCx := Subsingleton.elim ..
  obtain ⟨p⟩ := Disk.Layers.joined
  have first (x : X.pt s) (t) : (Pencil.extendX X).π.pt (e.symm (x.val,t)) = s := by
    rw [show (Pencil.extendX X).π = prod.fst ≫ X.π from rfl,Scheme.pt.pt_comp]
    exact (congrArg (Scheme.Hom.pt X.π) (congrArg Prod.fst (e.apply_symm_apply (x.val,t)))).trans x.property
  let u : C(I × X.pt s,(Pencil.extendX X).pt s) :=
    ⟨fun a => ⟨e.symm (a.2.val,p a.1),first _ _⟩,
      (e.symm.continuous.comp ((continuous_subtype_val.comp continuous_snd).prodMk
        (p.continuous.comp continuous_fst))).subtype_mk _⟩
  have mk (x : X.pt s) (b : Sp ℚ ⟶ PSpace (Fin 2)) :
      e.symm (x.val,b.pt ratCx) = (prod.lift (𝟙 X.X) (q ≫ b)).pt x.val := by
    apply e.injective
    rw [e.apply_symm_apply]
    change (_,_) = (Scheme.Hom.pt prod.fst _,Scheme.Hom.pt prod.snd _)
    rw [← Scheme.pt.pt_comp _ prod.fst,← Scheme.pt.pt_comp _ prod.snd,prod.lift_fst,prod.lift_snd,
      Scheme.pt.pt_id,Scheme.pt.pt_comp,show q.pt x.val = ratCx from read x]
  refine ⟨u,fun x => Subtype.ext ?_,fun x => Subtype.ext ?_⟩
  · change e.symm (x.val,p 0) = _
    rw [p.source,mk,oneLevel];rfl
  · change e.symm (x.val,p 1) = _
    rw [p.target,mk,twoLevel];rfl

#print axioms levels_join
end AbsoluteHodge.Bridge.Affine.Pencil.Gate
