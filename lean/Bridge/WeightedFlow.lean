module
public import Bridge.WeightedOrbit
public import OAI.NumberTheory.Transcendence.IteratedPeriods.MonodromyLogarithm

/-! The nilpotent orbit and the integral winding have the same intertwiner. -/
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


open IteratedPeriods.Monodromy
variable {L : GL m ℤ} {R : GL n ℤ}

def generator (L : GL m ℤ) := logarithm (L.val.map cx)

structure Lowering (L : GL m ℤ) (w : m → ℤ) : Prop where
  pure : IsQuasiUnipotent (L.val.map cx)
  drop : Drops (generator L) w

theorem exp_commutes (l : Lowering L w) (r : Lowering R v)
    (h : A * L.val = R.val * A) (u : Ultrafilter ℕ) (z : ℕ → ℂ) :
    matrixGerm u (fun _ => A.map cx) * (variationExp u z (generator L)).val =
      (variationExp u z (generator R)).val * matrixGerm u (fun _ => A.map cx) := by
  refine variation_square (logarithm_intertwine l.pure r.pure ?_) (logarithm_nil _) (logarithm_nil _) u z
  rw [← Matrix.map_mul,h,Matrix.map_mul]

variable {u : Ultrafilter ℕ} (k : LogScale u)

def Short (z : ℕ → ℂ) : Prop :=
  ∃ C : ℝ, ∀ᶠ i in u, ‖z i‖ ≤ C * k.height i

theorem change_bound {z : ℕ → ℂ} (l : Lowering L w) (hz : Short k z) :
    BoundedChange k w (variationExp u z (generator L)) :=
  bounded_variation (l.drop.moderate k hz.choose_spec) (logarithm_nil _)

theorem stationary (w : m → ℤ) : Lowering 1 w := by
  constructor
  · simpa using (one_quasi (n := m))
  intro i j ne
  simp [generator,logarithm_one] at ne

theorem stationary_exp (u : Ultrafilter ℕ) (z : ℕ → ℂ) :
    variationExp u z (generator (1 : GL m ℤ)) = 1 := by
  apply Units.ext
  simp [variationExp,generator,logarithm_one,matrixGerm_one]

end AbsoluteHodge.Bridge.OrbitFrame
