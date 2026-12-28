module
public import Bridge.Degree
public import Mathlib.Algebra.DirectSum.Basic

/-! Totalize an integer-indexed complex as a Plate DG via the graded direct sum. -/

@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge
open OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate
open OAI.NumberTheory.Transcendence
open CategoryTheory
open scoped DirectSum

variable {X Y Z : Cx.{0}} {i j : ℤ}

namespace Total

abbrev terms (X : Cx.{0}) := ⨁ i : ℤ, X.E i

def part (X : Cx.{0}) (i : ℤ) : terms X →+ terms X where
  toFun v := DirectSum.of _ i (v i)
  map_zero' := map_zero _
  map_add' v w := map_add _ (v i) (w i)

def diff (X : Cx.{0}) : terms X →+ terms X :=
  DirectSum.toAddMonoid fun i => (DirectSum.of _ (i+1)).comp (X.d rfl)

theorem part_of (X : Cx.{0}) (i j : ℤ) (x : X.E j) :
    part X i (DirectSum.of _ j x) = if i = j then DirectSum.of _ j x else 0 := by
  change DirectSum.of (fun k => ↥(X.E k)) i ((DirectSum.of (fun k => ↥(X.E k)) j x) i) = _
  by_cases h : i = j
  · subst i; rw [DirectSum.of_eq_same, ite_eq_left rfl]
  · rw [DirectSum.of_eq_of_ne _ _ _ h, map_zero, ite_eq_right h]

theorem diff_of (X : Cx.{0}) (i : ℤ) (x : X.E i) :
    diff X (DirectSum.of _ i x) = DirectSum.of _ (i+1) (X.d rfl x) :=
  DirectSum.toAddMonoid_of _ _ _

theorem diff_diff (X : Cx.{0}) (x : terms X) : diff X (diff X x) = 0 := by
  induction x using DirectSum.induction_on with
  | zero => simp
  | of i x => rw [diff_of, diff_of, X.d_d, map_zero]
  | add x y hx hy => simp only [map_add, hx, hy, add_zero]

theorem part_diff (X : Cx.{0}) (i : ℤ) (x : terms X) :
    part X i (diff X x) = diff X (part X (i-1) x) := by
  induction x using DirectSum.induction_on with
  | zero => simp
  | of j x =>
    rw [diff_of, part_of, part_of, apply_ite (diff X), map_zero, diff_of]
    simp only [sub_eq_iff_eq_add]
  | add x y hx hy => simp only [map_add, hx, hy]

theorem part_part (X : Cx.{0}) (i j : ℤ) (x : terms X) :
    part X i (part X j x) = if i = j then part X i x else 0 := by
  rw [show part X j x = DirectSum.of _ j (x j) from rfl, part_of]
  split
  · subst i; rfl
  · rfl

def push (f : X.Hom Y) : terms X →+ terms Y :=
  DirectSum.toAddMonoid fun i => (DirectSum.of _ i).comp (f.f i)

theorem push_of (f : X.Hom Y) (i : ℤ) (x : X.E i) :
    push f (DirectSum.of _ i x) = DirectSum.of _ i (f.f i x) :=
  DirectSum.toAddMonoid_of _ _ _

theorem part_push (f : X.Hom Y) (i : ℤ) (x : terms X) :
    part Y i (push f x) = push f (part X i x) := by
  induction x using DirectSum.induction_on with
  | zero => simp
  | of j x => rw [push_of, part_of, part_of, apply_ite (push f), map_zero, push_of]
  | add x y hx hy => simp only [map_add, hx, hy]

theorem diff_push (f : X.Hom Y) (x : terms X) :
    diff Y (push f x) = push f (diff X x) := by
  induction x using DirectSum.induction_on with
  | zero => simp
  | of j x => rw [push_of, diff_of, diff_of, push_of, f.comm]
  | add x y hx hy => simp only [map_add, hx, hy]

end Total

/-- The graded direct sum uses no bound on the degrees. The terms are small
because the carrier of a Plate DG lives in the lowest universe. -/
def total (X : Cx.{0}) : DG where
  carrier := Total.terms X
  d := Total.diff X
  part := Total.part X
  d_d := Total.diff_diff X
  part_d := Total.part_diff X
  part_part := Total.part_part X
  sum_part x := by
    classical
    exact ⟨DFinsupp.support x, DirectSum.sum_support_of x⟩

def totalMap (f : X.Hom Y) : (total X).Hom (total Y) where
  toAddMonoidHom := Total.push f
  map_deg := DG.ofDeg_zero.mpr (DG.Graded.of_part (Total.part_push f))
  d_map := Total.diff_push f

def totalIncl (X : Cx.{0}) (i : ℤ) : X.E i →+ total X :=
  DirectSum.of (fun k => ↥(X.E k)) i

theorem totalIncl_deg (x : X.E i) : (total X).Deg i (totalIncl X i x) :=
  (Total.part_of X i i x).trans (ite_eq_left rfl)

theorem totalIncl_d (h : i + 1 = j) (x : X.E i) :
    (total X).d (totalIncl X i x) = totalIncl X j (X.d h x) := by
  subst j; exact Total.diff_of _ _ _

@[simp] theorem totalMap_incl (f : X.Hom Y) (i : ℤ) (x : X.E i) :
    totalMap f (totalIncl X i x) = totalIncl Y i (f.f i x) := Total.push_of _ _ _

theorem total_induction {P : total X → Prop} (x : total X) (zero : P 0)
    (incl : ∀ i (y : X.E i), P (totalIncl X i y))
    (add : ∀ u v, P u → P v → P (u+v)) : P x :=
  DirectSum.induction_on (motive := P) (show Total.terms X from x) zero incl add

@[simp] theorem totalMap_id (X : Cx.{0}) :
    totalMap (Cx.Hom.id X) = (total X).id := by
  apply DG.Hom.ext
  intro x
  induction x using total_induction with
  | zero => simp
  | incl i x => rw [totalMap_incl]; rfl
  | add u v hu hv => rw [map_add, hu, hv, map_add]

@[simp] theorem totalMap_comp (g : Y.Hom Z) (f : X.Hom Y) :
    totalMap (g.comp f) = (totalMap g).comp (totalMap f) := by
  apply DG.Hom.ext
  intro x
  induction x using total_induction with
  | zero => simp
  | incl i x => rw [DG.Hom.comp_apply, totalMap_incl, totalMap_incl, totalMap_incl]; rfl
  | add u v hu hv => rw [map_add, hu, hv, map_add]

/-- Projection on a single term, inverse to the inclusion on this slice. -/
def totalProj (X : Cx.{0}) (i : ℤ) : total X →+ X.E i where
  toFun x := (show Total.terms X from x) i
  map_zero' := rfl
  map_add' _ _ := rfl

@[simp] theorem totalProj_incl (x : X.E i) :
    totalProj X i (totalIncl X i x) = x := DirectSum.of_eq_same (β := fun k => ↥(X.E k)) i x

theorem totalIncl_proj (x : total X) :
    totalIncl X i (totalProj X i x) = (total X).part i x := rfl

def totalSlice (X : Cx.{0}) (i : ℤ) : X.E i ≃+ (total X).slice i where
  toFun x := ⟨totalIncl X i x, totalIncl_deg x⟩
  invFun x := totalProj X i x.val
  left_inv := totalProj_incl
  right_inv x := Subtype.ext (DG.mem_slice.mp x.property).eq
  map_add' x y := Subtype.ext (map_add (totalIncl X i) x y)

def totalDegree (X : Cx.{0}) : X.Hom (degree (total X)) where
  f i := (totalSlice X i).toAddMonoidHom
  comm h x := Subtype.ext (totalIncl_d h x)

theorem totalDegree_natural (f : X.Hom Y) :
    (totalDegree Y).comp f = (degreeMap (totalMap f)).comp (totalDegree X) :=
  Cx.Hom.ext fun i x => Subtype.ext (totalMap_incl f i x).symm

theorem totalDegree_qiso (X : Cx.{0}) : (totalDegree X).Qiso :=
  Cx.Hom.qiso_of_bijective _ (fun i => (totalSlice X i).bijective)

def totalEquiv (X : Cx.{0}) (i : ℤ) : X.H i ≃+ (total X).Hi i :=
  (AddEquiv.ofBijective ((totalDegree X).H i) (totalDegree_qiso X i)).trans
    (degreeEquiv (total X) i)

theorem total_natural (f : X.Hom Y) (i : ℤ) (u : X.H i) :
    totalEquiv Y i (f.H i u) = (totalMap f).Hi i (totalEquiv X i u) := by
  change degreeEquiv (total Y) i (((totalDegree Y).H i) (f.H i u)) =
    (totalMap f).Hi i (degreeEquiv (total X) i (((totalDegree X).H i) u))
  rw [← degree_natural, ← AddMonoidHom.comp_apply, ← AddMonoidHom.comp_apply,
    ← Cx.Hom.comp_H, totalDegree_natural, Cx.Hom.comp_H]

theorem total_qiso_iff (f : X.Hom Y) : (totalMap f).QI ↔ f.Qiso := by
  rw [DG.Hom.qi_iff_Hi]
  apply forall_congr'
  intro i
  have he : totalEquiv Y i ∘ f.H i = (totalMap f).Hi i ∘ totalEquiv X i :=
    funext (total_natural f i)
  rw [← Function.Bijective.of_comp_iff' (totalEquiv Y i).bijective (f.H i), he,
    Function.Bijective.of_comp_iff ((totalMap f).Hi i) (totalEquiv X i).bijective]

theorem total_ge (h : X.IsGE i) : (total X).GE i := by
  intro j hj x hx
  have := h j hj
  rw [← hx.eq, ← totalIncl_proj, Subsingleton.elim (totalProj X j x) 0, map_zero]

theorem total_boundedBelow (h : X.BoundedBelow) : (total X).BddBelow := by
  obtain ⟨i, hi⟩ := h
  exact ⟨i, total_ge hi⟩

end AbsoluteHodge.Bridge
