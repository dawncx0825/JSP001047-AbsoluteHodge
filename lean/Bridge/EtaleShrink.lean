module
public import OAI.NumberTheory.Transcendence.Geo.Cx.Actions
public import Mathlib.Algebra.Group.Shrink

/-! Lower the universe of a diagram of cochain complexes whose terms
are small. Transport the differentials and arrows, preserving the graph
of every map at the cochain level. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.EtaleShrink
open OAI.NumberTheory.Transcendence CategoryTheory
universe u v w

variable (A : Cx.{u}) [∀ i, Small.{0} (A.E i)]

def termEquiv (i : ℤ) : Shrink.{0} (A.E i) ≃+ A.E i :=
  Shrink.addEquiv

def obj : Cx.{0} where
  E i := AddCommGrpCat.of (Shrink.{0} (A.E i))
  d {i j} h := (termEquiv A j).symm.toAddMonoidHom.comp
    ((A.d h).comp (termEquiv A i).toAddMonoidHom)
  d_d {i j k} h g x := by
    change (termEquiv A k).symm
      (A.d g ((termEquiv A j) ((termEquiv A j).symm (A.d h (termEquiv A i x))))) = 0
    rw [AddEquiv.apply_symm_apply, A.d_d, map_zero]

def up : (obj A).Hom A where
  f i := (termEquiv A i).toAddMonoidHom
  comm {i j} h x := ((termEquiv A j).apply_symm_apply (A.d h (termEquiv A i x))).symm

def down : A.Hom (obj A) where
  f i := (termEquiv A i).symm.toAddMonoidHom
  comm {i j} h x := by
    change (termEquiv A j).symm (A.d h (termEquiv A i ((termEquiv A i).symm x))) = _
    rw [AddEquiv.apply_symm_apply]
    rfl

@[simp] theorem up_down : (up A).comp (down A) = Cx.Hom.id A :=
  Cx.Hom.ext fun i x => (termEquiv A i).apply_symm_apply x

@[simp] theorem down_up : (down A).comp (up A) = Cx.Hom.id (obj A) :=
  Cx.Hom.ext fun i x => (termEquiv A i).symm_apply_apply x

theorem up_bijective (i : ℤ) : Function.Bijective ((up A).f i) :=
  (termEquiv A i).bijective

theorem up_qiso : (up A).Qiso := Cx.Hom.qiso_of_bijective _ (up_bijective A)

theorem isGE {i : ℤ} (h : A.IsGE i) : (obj A).IsGE i := by
  intro j hj
  have := h j hj
  exact (up_bijective A j).injective.subsingleton

variable {J : Type v} [Category.{w} J] (F : J ⥤ Cx.{u})
  [∀ X i, Small.{0} ((F.obj X).E i)]

def diagram : J ⥤ Cx.{0} where
  obj X := obj (F.obj X)
  map {X Y} f := ((down (F.obj Y)).comp (F.map f)).comp (up (F.obj X))
  map_id X := by
    rw [F.map_id]
    exact down_up (F.obj X)
  map_comp {X Y Z} f g := by
    rw [F.map_comp]
    change ((down _).comp ((F.map g).comp (F.map f))).comp (up _) =
      (((down _).comp (F.map g)).comp (up _)).comp (((down _).comp (F.map f)).comp (up _))
    rw [Cx.Hom.comp_assoc ((down _).comp (F.map g)), ← Cx.Hom.comp_assoc (up _),
      ← Cx.Hom.comp_assoc (up _), up_down, Cx.Hom.id_comp]
    rfl

def inclusion : Cx.NatX (diagram F) F where
  app X := up (F.obj X)
  naturality {X Y} f := by
    change _ = (up _).comp (((down _).comp (F.map f)).comp (up _))
    rw [← Cx.Hom.comp_assoc, ← Cx.Hom.comp_assoc, up_down, Cx.Hom.id_comp]
    rfl

def projection : Cx.NatX F (diagram F) where
  app X := down (F.obj X)
  naturality {X Y} f := by
    change (((down _).comp (F.map f)).comp (up _)).comp (down _) = _
    rw [Cx.Hom.comp_assoc, up_down, Cx.Hom.comp_id]
    rfl

theorem exists_small :
    ∃ (G : J ⥤ Cx.{0}) (u : Cx.NatX G F),
      ∀ X i, Function.Bijective ((u.app X).f i) :=
  ⟨diagram F, inclusion F, fun X i => up_bijective (F.obj X) i⟩

end AbsoluteHodge.Bridge.EtaleShrink
