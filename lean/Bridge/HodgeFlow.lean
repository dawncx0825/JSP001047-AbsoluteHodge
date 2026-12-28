module
public import Bridge.HodgeRational
public import Bridge.WeightedRead

/-! The matrix of a horizontal morphism gives a single integral arrow
on every corresponding pair of nilpotent orbits. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.OrbitFrame
open Matrix Filter
open OAI.NumberTheory.Transcendence Groups Schanuel.MovingFlags
open PeriodBounds PeriodBounds.MarkedSystems PeriodBounds.FlagInterpolation
open SchwarzBounds DigitWindows LimitStates HodgeBounds PP ArithmeticOrbits
attribute [local instance] binary
variable {n m : Type} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]
    {W : Hall} {X : HodgeSystem 2 W m} {Y : HodgeSystem 2 W n}
    {w : m → ℤ} {v : n → ℤ} {L : GL m ℤ} {R : GL n ℤ}
    {S : Scale ℕ} {Z : Type} {br : ℕ → MarkedOrbitBranch W Z}
    {N : ℕ} {k : LogScale S.U} {i : Z}
local notation "rat" => Int.castRingHom ℚ

def flowPack (S : Scale ℕ) (X : HodgeSystem 2 W m) (w : m → ℤ) (L : GL m ℤ)
    (g : ℕ → W.Mark) (z : ℕ → ℂ) :=
  Pack.one w (push (variationExp S.U z (generator L)).val (fuse S.U fun j => (X.fiber (g j)).F))

variable [Arena.Facts] (x : X.Integral) (y : Y.Integral)
    (p : ∀ j, Pick (br j).leaf i) (z : ℕ → ℂ)

include x in
theorem flow_eq (L : GL m ℤ) (w : m → ℤ) :
    flowPack S X w L (fun j => (br j).plays (p j)) z = moved (variationExp S.U z (generator L))
      ((weightScreen X x w).score S br p).pack := by
  apply Pack.ext
  · rfl
  · funext j
    fin_cases j <;> rfl

theorem flow_valid (L : GL m ℤ) (cl : MarkedOrbitBranch.Clusters S.U br)
    (fx : (weightScreen X x w).Fits N) : (flowPack S X w L (fun j => (br j).plays (p j)) z).Valid N := by
  rw [flow_eq x p]
  exact moved_valid (valid_at_cluster cl fx p)

include x y in
theorem flow_arrow (a : AdaptedWeight (X.fiber W.zero) w)
    (b : AdaptedWeight (Y.fiber W.zero) v) (f : X.Map Y)
    (hx : X.Horizontal) (hy : Y.Horizontal)
    (l : Lowering L w) (r : Lowering R v)
    (wind : f.β * L.val.map rat = R.val.map rat * f.β)
    (cl : MarkedOrbitBranch.Clusters S.U br) (k : LogScale S.U) :
    ∃ (A : Matrix n m ℤ) (d : ℚ), d ≠ 0 ∧ A.map rat = (d • f).β ∧
    (flowPack S X w L (fun j => (br j).plays (p j)) z).Arrow k (flowPack S Y v R (fun j => (br j).plays (p j)) z)
      (matrixGerm S.U fun _ => A) := by
  obtain ⟨A,c,hc,eq⟩ := system_panel f
  have hw : (c • f).β * L.val.map rat = R.val.map rat * (c • f).β := by
    change (c • f.β) * _ = _ * (c • f.β)
    rw [Matrix.smul_mul,Matrix.mul_smul,wind]
  refine ⟨A,c,hc,eq,?_⟩
  rw [flow_eq x p,flow_eq y p]
  exact moved_arrow ((system_grade x y a b (c • f) eq hx hy).arrow p k cl)
    (exp_commutes l r (clear_winding (c • f) eq hw) S.U z)

#print axioms flow_arrow
end AbsoluteHodge.Bridge.OrbitFrame
