module
public import Bridge.WeightedLimit

/-! Pass the readings on the nilpotent orbit to any quotient of a subobject
on which the inertia acts trivially. -/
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

variable {L : GL m ℤ} {R : GL n ℤ}
variable {S : Scale ℕ} {Z : Type} {br : ℕ → MarkedOrbitBranch W Z}
    {N : ℕ} [FullBand.Core] {k : LogScale S.U}
    {Γ : Type*} {T : Γ → Tint S k N} {P : Palette fun g => (T g).C}
    {i : Γ → Z} (p : ∀ g j, Pick (br j).leaf (i g)) (d : Γ → ℕ → ℤ)
    (hx : X.Horizontal) (hy : Y.Horizontal)

variable (z : Γ → ℕ → ℂ)


variable {ι : Type} [Fintype ι] [DecidableEq ι] {V : HodgeSystem 2 W ι}
    {u : ι → ℤ} (t : V.Integral) (c : AdaptedWeight (V.fiber W.zero) u)
    (q : X.Map V)

include a b c hy
theorem residue (r : Lowering R v) (hz : ∀ g, Short k (z g)) (hf : f.Mono)
    (hq : q.Epi) (anc : Anchors T P)
    (wind : f.β * L.val.map rat = R.val.map rat * f.β)
    (kill : q.β * L.val.map rat = q.β)
    (cl : MarkedOrbitBranch.Clusters S.U br)
    (fx : (weightScreen X x w).Fits N) (fy : (weightScreen Y y v).Fits N)
    (ft : (weightScreen V t u).Fits N)
    (read : Reads T P (OrbitScores p d z S Y y v R)) :
    Reads T P (fun g => (weightScreen V t u).score S br (p g)) := by
  have l := lowering_sub a b f r hf wind
  have hh := hy.mono hf
  have e := sub_orbit x y a b f p d hh hy z l r hz hf anc wind cl fx fy read
  rw [← still_score t p d z S]
  exact quotient_orbit x t a c q p d hh (hh.epi hq) z l (stationary _) hz hq anc
    (by simpa using kill) cl fx ft e

end AbsoluteHodge.Bridge.OrbitFrame
