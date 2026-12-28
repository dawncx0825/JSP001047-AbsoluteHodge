module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Stage.Unit
public import OAI.NumberTheory.Transcendence.Deep.CDGA.Basic

/-! The smooth de Rham stalk with its existing multiplication and differential,
viewed as a strictly graded-commutative differential algebra. -/

@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.SmoothPeriod

open OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate
open OAI.NumberTheory.Transcendence

variable {X : Type} [TopologicalSpace X] (M : Stage X) (x : X)

local notation "D" => Sheaf.stalk (Stage.deRham M) x

theorem germCup_even {i : ℤ} {a : D} (hi : Even i) (ha : (D).Deg i a)
    (b : D) : M.deRhamCup x a b = M.deRhamCup x b a := by
  induction b using DG.induction with
  | deg j b hb =>
    rw [M.deRhamCup_comm ha hb, tw_even _ (hi.mul_right j)]
  | add u v hu hv => simp only [map_add, AddMonoidHom.add_apply, hu, hv]

theorem germCup_odd {i : ℤ} {a : D} (hi : Odd i) (ha : (D).Deg i a)
    (b : D) : M.deRhamCup x a b = M.deRhamCup x ((D).odd b) a := by
  induction b using DG.induction with
  | deg j b hb =>
    rw [M.deRhamCup_comm ha hb, hb.odd, map_tw, tw_hom_apply]
    simp only [tw, Int.even_mul, Int.not_even_iff_odd.mpr hi, false_or]
  | add u v hu hv => simp only [map_add, AddMonoidHom.add_apply, hu, hv]

theorem germCup_odd_self {i : ℤ} {a : D} (hi : Odd i) (ha : (D).Deg i a) :
    M.deRhamCup x a a = 0 := by
  have e := M.deRhamCup_comm ha ha
  rw [tw_self, tw_odd _ hi] at e
  have h : (2 : ℂ) • M.deRhamCup x a a = 0 := by
    rw [two_smul]
    exact eq_neg_iff_add_eq_zero.mp e
  exact (smul_eq_zero.mp h).resolve_left (by norm_num)

@[implicit_reducible] def germRing : Ring (D) where
  __ := (D).inst
  one := M.germ x 1
  mul a b := M.deRhamCup x a b
  mul_assoc := M.deRhamCup_assoc x
  one_mul := M.deRhamCup_one_left x
  mul_one := M.deRhamCup_one_right x
  left_distrib a b c := map_add (M.deRhamCup x a) b c
  right_distrib a b c := by
    change M.deRhamCup x (a+b) c = _
    rw [map_add]; rfl
  zero_mul a := by
    change M.deRhamCup x 0 a = _
    rw [map_zero]; rfl
  mul_zero a := map_zero (M.deRhamCup x a)

/-- In the total ring of smooth germs the parity map is the sign involution. -/
@[implicit_reducible] def germCDGA : CDGA := by
  letI := germRing M x
  exact {
    carrier := D
    deg := (D).slice
    sign := {
      toFun := (D).odd
      map_zero' := map_zero _
      map_add' := map_add _
      map_one' := (M.deg_one.germ x).odd
      map_mul' := (M.deRhamCup x).odd_apply }
    sign_sign := (D).odd_odd
    one_mem := M.deg_one.germ x
    mul_mem := fun ha hb => (M.deRhamCup x).deg ha hb
    sign_even := fun hi ha => (DG.Deg.odd ha).trans (tw_even _ hi)
    sign_odd := fun hi ha => (DG.Deg.odd ha).trans (tw_odd _ hi)
    comm_even := fun hi ha => germCup_even M x hi ha
    comm_odd := fun hi ha => germCup_odd M x hi ha
    mul_self_odd := fun hi ha => germCup_odd_self M x hi ha
    d := (D).d
    d_mem := fun h => DG.Deg.d h
    d_mul := (M.deRhamCup x).d_apply
    d_sign := (D).d_odd
    d_d := (D).d_d }

theorem germCDGA_deg {i : ℤ} {a : D} :
    a ∈ (germCDGA M x).deg i ↔ (D).Deg i a := Iff.rfl

theorem germCDGA_d (a : D) : (germCDGA M x).d a = (D).d a := rfl

theorem germCDGA_mul (a b : germCDGA M x) :
    a * b = M.deRhamCup x a b := rfl

theorem germCDGA_one : (1 : germCDGA M x) = M.germ x 1 := rfl

theorem germCDGA_sign (a : D) :
    (germCDGA M x).sign a = (D).odd a := rfl

/-- The map of constant functions on a smooth stalk. -/
def germUnit : ℂ →+* germCDGA M x where
  toFun c := M.deRhamUnit x c
  map_zero' := map_zero (M.deRhamUnit x)
  map_add' := map_add (M.deRhamUnit x)
  map_one' := (M.deRhamUnit_smul x 1).trans (one_smul ℂ _)
  map_mul' := M.deRhamUnit_cup x

theorem germUnit_apply (c : ℂ) : germUnit M x c = M.deRhamUnit x c := rfl

def germConstants : ℂ →+* (germCDGA M x).constants :=
  ((germCDGA M x).toDeg0 (germUnit M x) (fun c =>
    (M.deRhamUnit x).deg₀ (DG.single_deg (M := ℂ) (i := 0) c))).codRestrict _
    (fun c => (M.deRhamUnit x).cycle (DG.single_cycle (M := ℂ) (i := 0) c))

theorem germConstants_val (c : ℂ) :
    (germConstants M x c).val.val = M.deRhamUnit x c := rfl

end AbsoluteHodge.Bridge.SmoothPeriod
