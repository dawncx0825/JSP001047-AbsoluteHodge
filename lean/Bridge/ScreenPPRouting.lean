module
public import Bridge.ScreenPPGrade
public import OAI.NumberTheory.Transcendence.PeriodBounds.ArithmeticOrbits.Dyadic.Matrices
public import OAI.NumberTheory.Transcendence.PeriodBounds.FlagInterpolation.ScaleBounds

/-! Pass the integral inclusion and quotient laws through a change of p-adic markings. The induced matrix is shared across all samples. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.PP
open OAI.NumberTheory.Transcendence PeriodBounds Schanuel.MovingFlags
open HodgeBounds SchwarzBounds DigitWindows LimitStates Filter Matrix FlagInterpolation
open scoped Alphabet

variable [Digit] {S : Scale ℕ} {k : LogScale S.U} {N : ℕ}
    {m n : Type} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    {r : ℕ → Region} [S.Brief r]

local notation "Zp" => ℤ_[Digit.val]

lemma run_back {X : ℕ → Type} [∀ i, Alphabet (X i)] [∀ i, AddCommGroup (X i)] [S.Narrow X]
    (T : LabelOperators S) (e : ∀ i, X i ≃+ X i) (a : T.Obj X) :
    T.run e a = T.back (fun i => (e i).symm.toAddMonoidHom) a := by
  refine le_antisymm ?_ (T.back_le_iff.mpr (T.arrow_run_symm e a))
  apply T.arrow_id_iff.mp
  apply ((T.arrow_run e a).comp
    (T.arrow_back (fun i => (e i).symm.toAddMonoidHom) a)).congr
  exact fun i => AddMonoidHom.ext fun y => (e i).apply_symm_apply y

def Aligns (A : ℕ → Matrix n m ℤ) (B : ℕ → Matrix n m Zp)
    (x : Score S m) (y : Score S n) : Prop :=
  ∀ i, (A i).map (Int.castRingHom Zp) * (x.g i).val = (y.g i).val * B i

variable {A : ℕ → Matrix n m ℤ} {B : ℕ → Matrix n m Zp}
    {x : Score S m} {y : Score S n}

lemma Aligns.forward (h : Aligns A B x y)
    (T : LabelOperators S) (v : T.Obj (fun i => CTag n (r i))) :
    T.forward (fun i => copP (r i) (B i)ᵀ) (T.run (fun i => relay (r i) (y.g i)) v) =
      T.run (fun i => relay (r i) (x.g i)) (T.forward (fun i => copZ (r i) (A i)ᵀ) v) := by
  simp only [T.run_eq_forward,relay_forward,← T.forward_comp]
  congr 1
  funext i
  rw [← copP_int, ← copP_mul, ← copP_mul]
  exact congrArg (copP _) (by simpa only [transpose_mul,Matrix.transpose_map] using congrArg Matrix.transpose (h i).symm)

lemma Aligns.back (h : Aligns A B x y)
    (T : LabelOperators S) (v : T.Obj (fun i => CTag m (r i))) :
    T.back (fun i => copP (r i) (B i)ᵀ) (T.run (fun i => relay (r i) (x.g i)) v) =
      T.run (fun i => relay (r i) (y.g i)) (T.back (fun i => copZ (r i) (A i)ᵀ) v) := by
  simp only [run_back,relay_symm,← T.back_comp]
  congr 1
  funext i
  have hi : B i * (x.g i)⁻¹.val = (y.g i)⁻¹.val * (A i).map (Int.castRingHom Zp) := by
    have ht := congrArg (fun z => (y.g i)⁻¹.val * z * (x.g i)⁻¹.val) (h i).symm
    rwa [← Matrix.mul_assoc,Units.inv_mul,Matrix.one_mul,Matrix.mul_assoc,
      Matrix.mul_assoc,Units.mul_inv,Matrix.mul_one] at ht
  rw [← copP_int, ← copP_mul, ← copP_mul]
  exact congrArg (copP _) (by simpa only [transpose_mul,Matrix.transpose_map] using congrArg Matrix.transpose hi)

end AbsoluteHodge.Bridge.PP
