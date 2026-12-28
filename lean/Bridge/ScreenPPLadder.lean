module
public import Mathlib.Analysis.SpecificLimits.Basic

/-! Extend an approximately anchored path in either direction by repeatedly lifting a fixed path against a variable path. Each lift halves the excess endpoint error. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.PP

open Filter Topology

/-- One horizontal operation preserving admissible vertical edges.
The two output errors share the arithmetic mean bound. -/
structure Ladder (Y : Type*) where
  edge : Y → Y → Prop
  left : Y → Y → Y
  right : Y → Y → Y
  lo : Y → ℝ → Prop
  hi : Y → ℝ → Prop
  lo_mono {x r s} : lo x r → r ≤ s → lo x s
  hi_mono {x r s} : hi x r → r ≤ s → hi x s
  base : ∀ ε : ℝ, 0 < ε → ∃ x y, edge x y ∧ lo x ε ∧ hi y ε
  bounded₁ {x r} : lo x r → ∃ R, hi x R
  bounded₂ {y r} : hi y r → ∃ R, lo y R
  rung (x y) : edge (left x y) (right x y)
  lift {x y u v} : edge x y → edge u v →
    edge (left x u) (left y v) ∧ edge (right x u) (right y v)
  contract {x y r s} : lo x r → hi y s →
    lo (left x y) ((r+s)/2) ∧ hi (right x y) ((r+s)/2)

namespace Ladder

variable {Y : Type*} (L : Ladder Y) {m n : ℕ}

def Chain (m n : ℕ) (x : ℤ → Y) : Prop :=
  ∀ j : ℤ, -(m : ℤ) ≤ j → j ≤ n → L.edge (x j) (x (j+1))

def Reach (m n : ℕ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ x, L.Chain m n x ∧ L.lo (x 0) ε ∧ L.hi (x 1) ε

def flip : Ladder Y where
  edge x y := L.edge y x
  left x y := L.right y x
  right x y := L.left y x
  lo := L.hi
  hi := L.lo
  lo_mono := L.hi_mono
  hi_mono := L.lo_mono
  base ε e := by
    obtain ⟨x,y,r,h,g⟩ := L.base ε e
    exact ⟨y,x,r,g,h⟩
  bounded₁ := L.bounded₂
  bounded₂ := L.bounded₁
  rung x y := L.rung y x
  lift e f := (L.lift f e).symm
  contract {x y r s} h g := by rw [add_comm]; exact (L.contract g h).symm

lemma reverse (h : L.Reach m n) : L.flip.Reach n m := by
  intro ε e
  obtain ⟨x,hx,h,g⟩ := h ε e
  refine ⟨fun i => x (1-i), ?_, ?_, ?_⟩
  · intro i hi gi
    change L.edge (x (1-(i+1))) (x (1-i))
    rw [show 1 - i = 1 - (i+1) + 1 by omega]
    exact hx _ (by omega) (by omega)
  · simpa only [flip,sub_zero] using g
  · simpa only [flip,sub_self] using h

lemma start : L.Reach 0 0 := by
  intro ε e
  obtain ⟨x,y,r,h,g⟩ := L.base ε e
  refine ⟨fun j => if j = 0 then x else y, ?_, ?_, ?_⟩
  · intro i h g
    have hi : i = 0 := by omega
    simpa [hi]
  · exact h
  · exact g

lemma lift_right {x y} (hx : L.Chain m n x) (hy : L.Chain m n y) :
    L.Chain m n (fun i => L.right (x i) (y i)) :=
  fun j h g => (L.lift (hx j h g) (hy j h g)).2

lemma half {x : ℤ → Y} (hx : L.Chain m n x) {ε : ℝ} (h : L.lo (x 0) ε)
    {R : ℝ} (g : L.hi (x 0) R) (k : ℕ) :
    ∃ y, L.Chain m n y ∧ L.hi (y 0) (ε + (1/2 : ℝ)^k * (R-ε)) := by
  induction k with
  | zero =>
    refine ⟨x, hx, ?_⟩
    ring_nf
    exact g
  | succ k ih =>
    obtain ⟨y,hy,hy0⟩ := ih
    refine ⟨_, L.lift_right hx hy, ?_⟩
    convert (L.contract h hy0).2 using 1
    ring

lemma extend (h : L.Reach m n) : L.Reach m (n+1) := by
  intro ε e
  obtain ⟨x,hx,x0,_⟩ := h (ε/2) (half_pos e)
  obtain ⟨R,r⟩ := L.bounded₁ x0
  have t : Tendsto (fun k : ℕ => ε/2 + (1/2 : ℝ)^k * (R-ε/2)) atTop (𝓝 (ε/2)) := by
    simpa using tendsto_const_nhds (x := ε/2) |>.add
      ((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1/2)
        (by norm_num)).mul_const (R-ε/2))
  obtain ⟨k,hk⟩ := (t.eventually (gt_mem_nhds (half_lt_self e))).exists
  obtain ⟨y,hy,hy0⟩ := L.half hx x0 r k
  have cc := L.contract (L.lo_mono x0 (half_le_self e.le)) (L.hi_mono hy0 hk.le)
  rw [add_self_div_two] at cc
  let z (i : ℤ) := if i ≤ 0 then L.left (x i) (y i) else L.right (x (i-1)) (y (i-1))
  refine ⟨z, ?_, ?_, ?_⟩
  · intro i hi gi
    rcases lt_trichotomy i 0 with il | rfl | ir
    · simp only [z, il.le, (by omega : i+1 ≤ 0), ↓reduceIte]
      exact (L.lift (hx i hi (by omega)) (hy i hi (by omega))).1
    · simpa [z] using L.rung (x 0) (y 0)
    · have h' := L.lift_right hx hy (i-1) (by omega) (by omega)
      simpa [z, not_le.mpr ir, show ¬i+1 ≤ 0 by omega] using h'
  · simpa [z] using cc.1
  · simpa [z] using cc.2

lemma reach (m n : ℕ) : L.Reach m n := by
  suffices h : ∀ m, L.Reach m 0 by
    induction n with
    | zero => exact h m
    | succ n ih => exact L.extend ih
  intro j
  induction j with
  | zero => exact L.start
  | succ j ih => exact L.flip.reverse (L.flip.extend (L.reverse ih))

end Ladder
end AbsoluteHodge.Bridge.PP
