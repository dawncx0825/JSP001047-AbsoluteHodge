module
public import Bridge.WeightedHodge

/-! Obtain all the complex bounds from a morphism of horizontal systems
in integral weight-adapted bases. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.OrbitFrame
open Matrix Filter
open scoped Topology
open OAI.NumberTheory.Transcendence Groups Schanuel.MovingFlags
open PeriodBounds PeriodBounds.MarkedSystems PeriodBounds.FlagInterpolation
open SchwarzBounds DigitWindows LimitStates HodgeBounds PP
open ArithmeticOrbits
attribute [local instance] binary
variable {n m : Type} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]
    {W : Hall} {X : HodgeSystem 2 W m} {Y : HodgeSystem 2 W n} {A : Matrix n m ℤ}

local notation "cx" => Int.castRingHom ℂ
local notation "dy" => Int.castRingHom ℤ_[2]

local notation "rat" => Int.castRingHom ℚ



variable {w : m → ℤ} {v : n → ℤ} (x : X.Integral) (y : Y.Integral)
    (a : AdaptedWeight (X.fiber W.zero) w) (b : AdaptedWeight (Y.fiber W.zero) v)
    (f : X.Map Y) (e : A.map rat = f.β)

include a b e

theorem system_grade (hx : X.Horizontal) (hy : Y.Horizontal) :
    GradedMap (weightScreen X x w) (weightScreen Y y v) A := by
  have ch : ∀ s, (X.fiber s).IsHom (Y.fiber s) (A.map cx) := by
    rw [system_cx f e]
    exact f.morph
  have fw (s) : Maps (X.fiber s).F (Y.fiber s).F (A.map cx) := by
    apply push_le.mp
    intro i
    exact ((ch s).strictF i).le.trans inf_le_right
  refine ⟨?_,Moves.system hx,along_horizontal hx a,Moves.system hy,along_horizontal hy b,
    Eventually.of_forall fw,Eventually.of_forall fw,system_action f e x y⟩
  have hw : Weighted w v (A.map cx) := by
    apply maps_std.mp
    apply push_le.mp
    intro i
    change (std (-w) i).map _ ≤ std (-v) i
    rw [← a i,← b i,(ch W.zero).strictW]
    exact inf_le_right
  apply (weighted_iff w v A).mpr
  intro i j lt
  have z := (weighted_iff ..).mp hw lt
  exact_mod_cast (show (A i j : ℂ) = 0 from z)

theorem system_retract (hi : f.Mono) :
    RetractsW (weightScreen X x w) (weightScreen Y y v) A := by
  have ch : (X.fiber W.zero).IsHom (Y.fiber W.zero) (A.map cx) := by
    rw [system_cx f e]
    exact f.morph _
  obtain ⟨B,hB⟩ := minj_iff_leftInverse.mp (system_injective f e hi)
  obtain ⟨hm,hw⟩ := diagonal_flags B a b
  have eq := diagonal_left ch hB
  exact ⟨⟨_,hm,eq⟩,⟨_,hm,hw,eq⟩⟩

theorem system_section (hi : f.Epi) :
    SplitsW (weightScreen X x w) (weightScreen Y y v) A := by
  have ch : (X.fiber W.zero).IsHom (Y.fiber W.zero) (A.map cx) := by
    rw [system_cx f e]
    exact f.morph _
  obtain ⟨B,hB⟩ := Matrix.mulVec_surjective_iff_exists_right_inverse.mp (system_surjective f e hi)
  obtain ⟨hm,hw⟩ := diagonal_flags B a b
  have eq := diagonal_right ch hB
  exact ⟨⟨_,hm,eq⟩,⟨_,hm,hw,eq⟩⟩

end AbsoluteHodge.Bridge.OrbitFrame
