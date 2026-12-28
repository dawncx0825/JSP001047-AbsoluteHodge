module
public import Bridge.WeightedDrop
public import OAI.NumberTheory.Transcendence.Shared.Grid.Matrix
public import OAI.NumberTheory.Transcendence.Groups.Structure.NilExp
/-! Functoriality of the moving exponential under rectangular maps. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.OrbitFrame
open Matrix Filter
open OAI.NumberTheory.Transcendence Schanuel.MovingFlags Groups PeriodBounds.FlagInterpolation
variable {n : Type} [Fintype n] [DecidableEq n] {u : Ultrafilter ℕ}
    {k : LogScale u} {w : n → ℤ} {M N : ℕ → Matrix n n ℂ}


variable {D : Matrix n n ℂ} {z : ℕ → ℂ}


variable {m : Type} [DecidableEq m] [Fintype m] {B : Matrix m m ℂ}
    {A : Matrix n m ℂ}

theorem exponential_square (a : A * B = D * A) (b : IsNilpotent B) (d : IsNilpotent D) :
    A * NormedSpace.exp B = NormedSpace.exp D * A := by
  have hb : B ^ (Fintype.card m + Fintype.card n) = 0 := by
    rw [pow_add,isNilpotent_iff_pow_card.mp b,Matrix.zero_mul]
  have hd : D ^ (Fintype.card m + Fintype.card n) = 0 := by
    rw [pow_add,isNilpotent_iff_pow_card.mp d,Matrix.mul_zero]
  have power (r : ℕ) : A * B ^ r = D ^ r * A := by
    induction r with
    | zero => simp
    | succ r h =>
      rw [pow_succ,pow_succ,← Matrix.mul_assoc,h,Matrix.mul_assoc,a,Matrix.mul_assoc]
  rw [Grid.exp_of_pow_zero ℂ hb,Grid.exp_of_pow_zero ℂ hd,Matrix.mul_sum,Matrix.sum_mul]
  exact Finset.sum_congr rfl fun i _ => by rw [Matrix.mul_smul,Matrix.smul_mul,power]

theorem variation_square (a : A * B = D * A) (b : IsNilpotent B) (d : IsNilpotent D)
    (u : Ultrafilter ℕ) (z : ℕ → ℂ) :
    matrixGerm u (fun _ => A) * (variationExp u z B).val =
    (variationExp u z D).val * matrixGerm u (fun _ => A) := by
  simp only [variationExp,← matrixGerm_mul]
  apply matrixGerm_congr
  refine Eventually.of_forall fun j => exponential_square ?_ (b.smul _) (d.smul _)
  rw [Matrix.mul_smul,Matrix.smul_mul,a]

end AbsoluteHodge.Bridge.OrbitFrame
