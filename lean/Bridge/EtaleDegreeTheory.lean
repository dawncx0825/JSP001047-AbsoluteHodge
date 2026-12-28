module
public import Bridge.EtaleDegree
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.DiagramTheory

/-! Contravariant diagrams of small complexes as Plate theories. -/

@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge
open OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate
open OAI.NumberTheory.Transcendence
open CategoryTheory Opposite

universe u v
variable {C : Type u} [Category.{v} C]
variable {F G K : Cᵒᵖ ⥤ Cx.{0}}

/-- The totalized chain-level functor. -/
def totalTheory (F : Cᵒᵖ ⥤ Cx.{0}) : Theory C where
  obj X := total (F.obj (op X))
  pull f := totalMap (F.map f.op)
  pull_id X x := by
    rw [op_id, F.map_id, show 𝟙 (F.obj (op X)) = Cx.Hom.id _ from rfl, totalMap_id]
    rfl
  pull_comp f g x := by
    rw [op_comp, F.map_comp]
    change totalMap ((F.map f.op).comp (F.map g.op)) x = _
    rw [totalMap_comp]
    rfl

def totalTheoryMap (a : Cx.NatX F G) : (totalTheory F).Hom (totalTheory G) where
  app X := totalMap (a.app (op X))
  natural f x := by
    change (totalMap _).comp (totalMap (F.map f.op)) x =
      (totalMap (G.map f.op)).comp (totalMap _) x
    rw [← totalMap_comp, ← totalMap_comp, a.naturality]

@[simp] theorem totalTheoryMap_id (F : Cᵒᵖ ⥤ Cx.{0}) :
    totalTheoryMap (Cx.NatX.id F) = (totalTheory F).id :=
  Theory.Hom.ext fun _ x => DFunLike.congr_fun (totalMap_id _) x

@[simp] theorem totalTheoryMap_comp (b : Cx.NatX G K) (a : Cx.NatX F G) :
    totalTheoryMap (b.comp a) = (totalTheoryMap b).comp (totalTheoryMap a) :=
  Theory.Hom.ext fun X x =>
    DFunLike.congr_fun (totalMap_comp (b.app (op X)) (a.app (op X))) x

theorem totalTheoryMap_qiso_iff (a : Cx.NatX F G) (X : C) :
    ((totalTheoryMap a).app X).QI ↔ (a.app (op X)).Qiso := total_qiso_iff _

theorem totalTheory_ge {X : C} {i : ℤ} (h : (F.obj (op X)).IsGE i) :
    ((totalTheory F).obj X).GE i := total_ge h

/-- Slicing a Plate theory yields a contravariant diagram of complexes. -/
def degreeTheory (T : Theory C) : Cᵒᵖ ⥤ Cx.{0} where
  obj X := degree (T.obj X.unop)
  map f := degreeMap (T.pull f.unop)
  map_id X := by
    rw [unop_id, show T.pull (𝟙 X.unop) = (T.obj X.unop).id from
      DG.Hom.ext (T.pull_id _), degreeMap_id]
    rfl
  map_comp f g := by
    rw [unop_comp, show T.pull (g.unop ≫ f.unop) = (T.pull g.unop).comp (T.pull f.unop)
      from DG.Hom.ext (T.pull_comp _ _), degreeMap_comp]
    rfl

def degreeTheoryMap {T U : Theory C} (a : T.Hom U) :
    Cx.NatX (degreeTheory T) (degreeTheory U) where
  app X := degreeMap (a.app X.unop)
  naturality f := by
    change (degreeMap (U.pull f.unop)).comp (degreeMap _) =
      (degreeMap _).comp (degreeMap (T.pull f.unop))
    rw [← degreeMap_comp, ← degreeMap_comp]
    exact congrArg degreeMap (DG.Hom.ext fun x => (a.natural f.unop x).symm)

section Collapse
variable {A B : DG}

def totalCollapseAdd (A : DG) : total (degree A) →+ A :=
  DirectSum.toAddMonoid (fun i => term A i)

theorem totalCollapseAdd_incl (A : DG) (i : ℤ) (x : (degree A).E i) :
    totalCollapseAdd A (totalIncl (degree A) i x) = term A i x :=
  DirectSum.toAddMonoid_of _ _ _

/-- Reassembling the slices of a DG recovers the original DG. -/
def totalCollapse (A : DG) : (total (degree A)).Hom A :=
  DG.Hom.mkZero (totalCollapseAdd A) (by
    intro i x hx
    rw [← hx.eq, ← totalIncl_proj, totalCollapseAdd_incl]
    exact term_deg _) (by
    intro x
    induction x using total_induction with
    | zero => simp
    | incl i y => rw [totalCollapseAdd_incl, totalIncl_d rfl, totalCollapseAdd_incl]; rfl
    | add u v hu hv => simp only [map_add, hu, hv])

@[simp] theorem totalCollapse_incl (A : DG) (i : ℤ) (x : (degree A).E i) :
    totalCollapse A (totalIncl (degree A) i x) = term A i x := totalCollapseAdd_incl _ _ _

theorem totalCollapse_bijective (A : DG) : Function.Bijective (totalCollapse A) := by
  rw [DG.Hom.bijective_iff_slice]
  intro i
  rw [← Function.Bijective.of_comp_iff _ (totalSlice (degree A) i).bijective]
  have he : (totalCollapse A).slice i ∘ totalSlice (degree A) i =
      (id : A.slice i → A.slice i) :=
    funext fun x => Subtype.ext (totalCollapse_incl A i x)
  rw [he]
  exact Function.bijective_id

theorem totalCollapse_qi (A : DG) : (totalCollapse A).QI :=
  (totalCollapse A).qi_of_bijective (totalCollapse_bijective A)

theorem totalCollapse_natural (f : A.Hom B) :
    (totalCollapse B).comp (totalMap (degreeMap f)) = f.comp (totalCollapse A) := by
  apply DG.Hom.ext
  intro x
  induction x using total_induction with
  | zero => simp
  | incl i y => rw [DG.Hom.comp_apply, DG.Hom.comp_apply, totalMap_incl,
      totalCollapse_incl, totalCollapse_incl]; rfl
  | add u v hu hv => rw [map_add, hu, hv, map_add]

theorem totalCollapse_degree (A : DG) :
    (degreeMap (totalCollapse A)).comp (totalDegree (degree A)) = Cx.Hom.id (degree A) :=
  Cx.Hom.ext fun i x => Subtype.ext (totalCollapse_incl A i x)

theorem totalCollapse_Hi (A : DG) (i : ℤ) (x : (degree A).H i) :
    (totalCollapse A).Hi i (totalEquiv (degree A) i x) = degreeEquiv A i x := by
  change (totalCollapse A).Hi i (degreeEquiv _ i (((totalDegree (degree A)).H i) x)) = _
  rw [← degree_natural, ← AddMonoidHom.comp_apply, ← Cx.Hom.comp_H,
    totalCollapse_degree, Cx.Hom.id_H]
  rfl

end Collapse

def totalCollapseTheory (T : Theory C) : (totalTheory (degreeTheory T)).Hom T where
  app X := totalCollapse (T.obj X)
  natural f x := DFunLike.congr_fun (totalCollapse_natural (T.pull f)) x

theorem totalCollapseTheory_bijective (T : Theory C) (X : C) :
    Function.Bijective ((totalCollapseTheory T).app X) := totalCollapse_bijective _

theorem totalCollapseTheory_qi (T : Theory C) (X : C) :
    ((totalCollapseTheory T).app X).QI := totalCollapse_qi _

/-- The inverse of the reassembly map is natural on the whole diagram. -/
def totalExpandTheory (T : Theory C) : T.Hom (totalTheory (degreeTheory T)) where
  app X := (totalCollapse (T.obj X)).inverse₀ (totalCollapse_bijective _)
  natural {X Y} f x := by
    apply (totalCollapse_bijective (T.obj X)).1
    exact ((totalCollapse (T.obj X)).apply_inverse₀ (totalCollapse_bijective _)
      (T.pull f x)).trans ((congrArg (T.pull f) ((totalCollapse (T.obj Y)).apply_inverse₀
        (totalCollapse_bijective _) x).symm).trans
        ((totalCollapseTheory T).natural f
          ((totalCollapse (T.obj Y)).inverse₀ (totalCollapse_bijective _) x)).symm)

@[simp] theorem totalCollapse_expand (T : Theory C) :
    (totalCollapseTheory T).comp (totalExpandTheory T) = T.id :=
  Theory.Hom.ext fun X x =>
    (totalCollapse (T.obj X)).apply_inverse₀ (totalCollapse_bijective _) x

@[simp] theorem totalExpand_collapse (T : Theory C) :
    (totalExpandTheory T).comp (totalCollapseTheory T) = (totalTheory (degreeTheory T)).id :=
  Theory.Hom.ext fun X x =>
    (totalCollapse (T.obj X)).inverse₀_apply (totalCollapse_bijective _) x

/-- The canonical identification in the other direction is natural as well. -/
def totalDegreeNat (F : Cᵒᵖ ⥤ Cx.{0}) : Cx.NatX F (degreeTheory (totalTheory F)) where
  app X := totalDegree (F.obj X)
  naturality f := (totalDegree_natural (F.map f)).symm

theorem totalDegreeNat_qiso (F : Cᵒᵖ ⥤ Cx.{0}) (X : Cᵒᵖ) :
    ((totalDegreeNat F).app X).Qiso := totalDegree_qiso _

end AbsoluteHodge.Bridge
