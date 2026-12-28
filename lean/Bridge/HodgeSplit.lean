module
public import Bridge.HodgeTransfer
public import Bridge.HodgeIndex
public import OAI.NumberTheory.Transcendence.PeriodBounds.ArithmeticOrbits.Dyadic.Matrices

/-! Clear the auxiliary inverse separately. Its scalar denominator
need not be invertible on any digit ring. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.PP
open OAI.NumberTheory.Transcendence.PeriodBounds
open OAI.NumberTheory.Transcendence.Schanuel.MovingFlags
open Filter LimitStates FlagInterpolation FullBand SchwarzBounds DigitWindows Matrix
open scoped Alphabet
variable {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
local notation "rat" => Int.castRingHom ℚ

omit [DecidableEq I] [DecidableEq J] in
theorem denominator (B : Matrix I J ℚ) :
    ∃ (A : Matrix I J ℤ) (n : ℕ), 0 < n ∧ A.map rat = (n:ℚ) • B := by
  obtain ⟨d,h⟩ := IsLocalization.exist_integer_multiples_of_finite
    (nonZeroDivisors ℤ) (fun p : I × J => B p.1 p.2)
  choose w hw using h
  have nn := nonZeroDivisors.ne_zero d.property
  refine ⟨Matrix.of (fun i j => d.val * w (i,j)),(d.val^2).toNat,
    (by have hpos := sq_pos_of_ne_zero nn; omega),?_⟩
  ext i j
  change ((d.val * w (i,j) : ℤ) : ℚ) = _ * B i j
  have eq : (w (i,j) : ℚ) = d.val * B i j := by
    simpa only [zsmul_eq_mul] using (show (w (i,j) : ℚ) = d.val • B i j from hw (i,j))
  rw [Int.cast_mul,eq,← Int.cast_natCast,Int.toNat_of_nonneg (sq_nonneg _),Int.cast_pow]
  ring

variable [Digit]
omit [DecidableEq J] in
theorem scalar_comp (f : Matrix J I ℤ) (g : Matrix I J ℤ) {n : ℕ}
    (eq : (g.map rat) * (f.map rat) = (n:ℚ) • (1 : Matrix I I ℚ)) (R : Region) :
    (copZ R fᵀ).comp (copZ R gᵀ) = n • AddMonoidHom.id (CTag I R) := by
  have prod : g * f = n • (1 : Matrix I I ℤ) := by
    rw [← Matrix.map_mul] at eq
    ext i j
    have p := congrFun (congrFun eq i) j
    by_cases h : i = j
    · subst j
      simp at p ⊢
      exact_mod_cast p
    · simp [h] at p ⊢
      exact p
  rw [← copP_int,← copP_int,← copP_mul,← Matrix.map_mul,← transpose_mul,prod]
  have e : ((n • (1 : Matrix I I ℤ))ᵀ).map (Int.castRingHom ℤ_[Digit.val]) =
      n • (1 : Matrix I I ℤ_[Digit.val]) := by
    ext i j
    rw [Matrix.map_apply,Matrix.transpose_apply,Matrix.smul_apply,Matrix.smul_apply]
    by_cases h : i = j
    · subst j; simp
    · simp [h,Ne.symm h]
  rw [e,copP_nsmul,copP_one]

#print axioms denominator
#print axioms scalar_comp
end AbsoluteHodge.Bridge.PP
