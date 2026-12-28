module
public import Bridge.EtaleShrink
public import OAI.NumberTheory.Transcendence.Geo.Cx.Subcomplex
public import OAI.NumberTheory.Transcendence.Geo.Cx.Actions

/-! Choose cycles and primitives on a small family of representatives.
Closure under all arrows between representatives makes the subcomplex natural. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.SmallModel
open CategoryTheory OAI.NumberTheory.Transcendence
universe u v
variable {J : Type u} [Category.{v} J] {I : Type}
structure Cover (J : Type u) [Category.{v} J] (I : Type) where
  z : I → J
  r : J → I
  e (X) : X ≅ z (r X)
  small (a b : I) : Small.{0} (z a ⟶ z b)

variable (P : Cover J I) (F : J ⥤ Cx.{1})
  [∀ X i, Small.{0} ((F.obj X).H i)]
local instance homSmall (a b : I) : Small.{0} (P.z a ⟶ P.z b) := P.small a b

inductive Word : I → ℤ → Type
  | cycle (a i) (x : Shrink.{0} ((F.obj (P.z a)).H i)) : Word a i
  | move {a b i} (f : Shrink.{0} (P.z a ⟶ P.z b)) (x : Word a i) : Word b i
  | zero {a i} : Word a i
  | add {a i} (x y : Word a i) : Word a i
  | neg {a i} (x : Word a i) : Word a i
  | diff {a i} (x : Word a i) : Word a (i+1)
  | prim {a i} (x : Word a i) : Word a (i-1)

open Classical in
def primitive (A : Cx.{1}) {i : ℤ} (x : A.E i) : A.E (i-1) :=
  if h : A.Bdry x then h.choose else 0

theorem d_primitive (A : Cx.{1}) {i : ℤ} {x : A.E i} (h : A.Bdry x) :
    A.d (sub_add_cancel i 1) (primitive A x) = x := by
  rw [primitive, dite_eq_left h]
  exact h.choose_spec

def eval : {a : I} → {i : ℤ} → Word P F a i → (F.obj (P.z a)).E i
  | _, _, .cycle a i x => ((F.obj (P.z a)).cl_surj ((equivShrink _).symm x)).choose
  | _, _, .move f x => (F.map ((equivShrink _).symm f)).f _ (eval x)
  | _, _, .zero => 0
  | _, _, .add x y => eval x + eval y
  | _, _, .neg x => -eval x
  | _, _, .diff x => (F.obj _).d rfl (eval x)
  | _, _, .prim x => primitive _ (eval x)

def Good (X : J) (i : ℤ) (x : (F.obj X).E i) : Prop :=
  ∃ w : Word P F (P.r X) i, eval P F w = (F.map (P.e X).hom).f i x

omit [∀ X i, Small.{0} ((F.obj X).H i)] in
theorem cancel {X Y : J} (u : X ≅ Y) (i : ℤ) (x : (F.obj X).E i) :
    (F.map u.inv).f i ((F.map u.hom).f i x) = x := by
  change ((F.map u.hom ≫ F.map u.inv).f i x) = x
  rw [← F.map_comp, Iso.hom_inv_id, F.map_id]
  rfl

theorem move_good {X Y : J} (f : X ⟶ Y) {i : ℤ} {x : (F.obj X).E i}
    (h : Good P F X i x) : Good P F Y i ((F.map f).f i x) := by
  obtain ⟨w,hw⟩ := h
  refine ⟨.move ((equivShrink _) ((P.e X).inv ≫ f ≫ (P.e Y).hom)) w, ?_⟩
  rw [eval, Equiv.symm_apply_apply, hw]
  simp only [F.map_comp, Cx.comp_f, AddMonoidHom.comp_apply, cancel]

def part (X : J) : (F.obj X).Subcomplex where
  obj i := {
    carrier := {x | Good P F X i x}
    zero_mem' := ⟨.zero, by rw [eval, map_zero]⟩
    add_mem' := by
      rintro x y ⟨a,ha⟩ ⟨b,hb⟩
      exact ⟨.add a b, by rw [eval, ha, hb, map_add]⟩
    neg_mem' := by
      rintro x ⟨a,ha⟩
      exact ⟨.neg a, by rw [eval, ha, map_neg]⟩ }
  d_mem := by
    rintro i j rfl x ⟨a,ha⟩
    exact ⟨.diff a, by rw [eval, ha, (F.map (P.e X).hom).comm]⟩


variable (X : J) (i : ℤ)
def lift (w : Word P F (P.r X) i) : (part P F X).cx.E i :=
  ⟨(F.map (P.e X).inv).f i (eval P F w), w, (cancel F (P.e X).symm i _).symm⟩

theorem small_part : Small.{0} ((part P F X).cx.E i) := by
  refine small_of_surjective (f := lift P F X i) ?_
  intro x
  obtain ⟨w,hw⟩ := x.property
  refine ⟨w, Subtype.ext ?_⟩
  exact (congrArg ((F.map (P.e X).inv).f i) hw).trans (cancel F (P.e X) i _)

theorem part_qiso : (part P F X).ι.Qiso := by
  intro n
  constructor
  · apply (Cx.Hom.H_inj_iff _ _).mpr
    intro x _ hb
    obtain ⟨w,hw⟩ := x.property
    refine ⟨lift P F X (n-1) (.prim w), Subtype.ext ?_⟩
    change (F.obj X).d (sub_add_cancel n 1)
      ((F.map (P.e X).inv).f _ (eval P F (.prim w))) = x.val
    rw [eval, (F.map (P.e X).inv).comm, hw]
    have h : (F.obj X).Bdry x.val := hb
    rw [d_primitive _ (h.map (F.map (P.e X).hom)), cancel]
  · intro y
    let a := (F.map (P.e X).hom).H n y
    let w := Word.cycle (P := P) (F := F) (P.r X) n ((equivShrink _) a)
    have hw : (F.obj _).Cycle (eval P F w) ∧ (F.obj _).cl (eval P F w) = a := by
      unfold w
      rw [eval]
      have e := ((F.obj (P.z (P.r X))).cl_surj ((equivShrink _).symm ((equivShrink _) a))).choose_spec
      exact ⟨e.1,e.2.trans (Equiv.symm_apply_apply _ _)⟩
    let x := lift P F X n w
    have hx : (part P F X).cx.Cycle x :=
      Subtype.ext (hw.1.map (F.map (P.e X).inv))
    refine ⟨(part P F X).cx.cl x, ?_⟩
    rw [Cx.Hom.H_cl _ hx]
    change (F.obj X).cl ((F.map (P.e X).inv).f _ (eval P F w)) = _
    rw [← Cx.Hom.H_cl _ hw.1, hw.2]
    unfold a
    rw [← AddMonoidHom.comp_apply, ← Cx.comp_H, ← F.map_comp, Iso.hom_inv_id, F.map_id]
    exact DFunLike.congr_fun (Cx.Hom.id_H _) _


def model : J ⥤ Cx.{1} where
  obj Y := (part P F Y).cx
  map {U V} f := (F.map f).restrict (A := part P F U) (B := part P F V)
    (fun _ _ h => move_good P F f h)
  map_id Y := Cx.Hom.ext fun n x => Subtype.ext (by
    change (F.map (𝟙 Y)).f n x.val = x.val
    rw [F.map_id]; rfl)
  map_comp f g := Cx.Hom.ext fun n x => Subtype.ext (by
    change (F.map (f ≫ g)).f n x.val = (F.map g).f n ((F.map f).f n x.val)
    rw [F.map_comp]; rfl)

def into : Cx.NatX (model P F) F where
  app Y := (part P F Y).ι
  naturality _ := rfl

include P in
theorem replacement :
    ∃ (G : J ⥤ Cx.{0}) (u : Cx.NatX G F), u.Qiso ∧
      ∀ Y n, Function.Injective ((u.app Y).f n) := by
  let : ∀ Y n, Small.{0} (((model P F).obj Y).E n) := small_part P F
  refine ⟨EtaleShrink.diagram (model P F), (into P F).comp (EtaleShrink.inclusion _),
    fun Y => (part_qiso P F Y).comp (EtaleShrink.up_qiso ((model P F).obj Y)), ?_⟩
  intro Y n
  exact Subtype.val_injective.comp (EtaleShrink.up_bijective ((model P F).obj Y) n).injective

end AbsoluteHodge.Bridge.SmallModel
