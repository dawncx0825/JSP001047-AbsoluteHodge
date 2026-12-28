module
public import Bridge.WeightedScreen
public import Bridge.MovingPassage
public import Bridge.MovingScreen
public import Bridge.ScreenPPSequence

/-! Intertwine unbounded integral turns before taking the subquotient. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.OrbitFrame
open Matrix Filter
open scoped Topology
open OAI.NumberTheory.Transcendence Schanuel.MovingFlags
open PeriodBounds PeriodBounds.MarkedSystems PeriodBounds.FlagInterpolation
open SchwarzBounds DigitWindows LimitStates HodgeBounds PP
variable [Digit] {n m : Type} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]
    {W : Hall} {S : Scale ℕ} {Z : Type} {b : ℕ → MarkedOrbitBranch W Z}
    {X : Screen W m} {Y : Screen W n}
    {A : Matrix n m ℤ}

local notation "cx" => Int.castRingHom ℂ
local notation "dy" => Int.castRingHom ℤ_[Digit.val]


variable {L : GL m ℤ} {R : GL n ℤ}

omit [Digit] in
theorem turn_commutes (h : A * L.val = R.val * A) (d : ℤ) :
    A * (L ^ d).val = (R ^ d).val * A := by
  have inv : A * L⁻¹.val = R⁻¹.val * A := by
    calc
      _ = R⁻¹.val * (R.val * A) * L⁻¹.val := by rw [← Matrix.mul_assoc,Units.inv_mul,Matrix.one_mul]
      _ = _ := by rw [← h,Matrix.mul_assoc,Matrix.mul_assoc,Units.mul_inv,Matrix.mul_one]
  induction d using Int.induction_on with
  | zero => simp
  | succ i ih =>
    rw [_root_.zpow_add,_root_.zpow_add,zpow_one,zpow_one,Units.val_mul,Units.val_mul,
      ← Matrix.mul_assoc,ih,Matrix.mul_assoc,h,Matrix.mul_assoc]
  | pred i ih =>
    rw [sub_eq_add_neg,_root_.zpow_add,_root_.zpow_add,_root_.zpow_neg_one,_root_.zpow_neg_one,
      Units.val_mul,Units.val_mul,← Matrix.mul_assoc,ih,Matrix.mul_assoc,inv,Matrix.mul_assoc]

def spun (M : GL m ℤ) (d : ℕ → ℤ) (s : Score S m) : Score S m :=
  { s with g := fun j => GeneralLinearGroup.map dy (M ^ d j) * s.g j }

theorem unspun (d : ℕ → ℤ) (s : Score S m) : spun 1 d s = s := by
  simp [spun]

theorem align_spun {x : Score S m} {y : Score S n} (d : ℕ → ℤ)
    (h : A * L.val = R.val * A)
    (g : Aligns (fun _ => A) (fun _ => A.map dy) x y) :
    Aligns (fun _ => A) (fun _ => A.map dy) (spun L d x) (spun R d y) := by
  intro j
  have e := congrArg (fun B => Matrix.map B dy) (turn_commutes h (d j))
  rw [Matrix.map_mul,Matrix.map_mul] at e
  change A.map dy * ((L ^ d j).val.map dy * (x.g j).val) =
    ((R ^ d j).val.map dy * (y.g j).val) * A.map dy
  rw [← Matrix.mul_assoc,e,Matrix.mul_assoc,g j,Matrix.mul_assoc]

end AbsoluteHodge.Bridge.OrbitFrame
