module
public import Bridge.WeightedChange
public import OAI.NumberTheory.Transcendence.Groups.Structure.NilExp
/-! Fixed polynomials preserve the bound in rescaled coordinates. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.OrbitFrame
open Matrix Filter
open OAI.NumberTheory.Transcendence Schanuel.MovingFlags Groups PeriodBounds.FlagInterpolation
variable {n : Type} [Fintype n] [DecidableEq n] {u : Ultrafilter ℕ}
    {k : LogScale u} {w : n → ℤ} {M N : ℕ → Matrix n n ℂ}

def Moderate (k : LogScale u) (w : n → ℤ) (M : ℕ → Matrix n n ℂ) : Prop :=
  k.log.All .sub (turn k w w (matrixGerm u M))

namespace Moderate

lemma zero : Moderate k w (fun _ => 0) := by
  unfold Moderate
  rw [matrixGerm_zero,turn_zero]
  exact fun _ _ => k.log.good_zero

lemma one : Moderate k w (fun _ => 1) := by
  unfold Moderate
  rw [matrixGerm_one]
  apply turn_sub
  · intro i j
    rw [Matrix.one_apply]
    split
    · exact k.log.sub_one
    · exact k.log.good_zero
  · apply (weighted_iff ..).mpr
    intro i j h
    exact Matrix.one_apply_ne (show i ≠ j by rintro rfl; exact lt_irrefl _ h)

lemma add (h : Moderate k w M) (g : Moderate k w N) : Moderate k w (fun i => M i + N i) := by
  unfold Moderate at *
  rw [matrixGerm_add,turn_add]
  exact h.add g

lemma mul (h : Moderate k w M) (g : Moderate k w N) : Moderate k w (fun i => M i * N i) := by
  unfold Moderate at *
  rw [matrixGerm_mul,turn_mul k w w w]
  exact h.mul g

lemma scale (h : Moderate k w M) (c : ℂ) : Moderate k w (fun i => c • M i) := by
  unfold Moderate at *
  rw [matrixGerm_smul u M (fun _ => c)]
  intro i j
  rw [turn_apply,Matrix.smul_apply,smul_eq_mul,mul_left_comm,← turn_apply]
  exact (k.log.sub_const c).mul (h i j)

lemma power (h : Moderate k w M) (r : ℕ) : Moderate k w (fun i => M i ^ r) := by
  induction r with
  | zero => simpa using (one (k := k) (w := w))
  | succ r ih => simp only [pow_succ]; exact ih.mul h

lemma series (h : Moderate k w M) (c : ℕ → ℂ) (r : ℕ) :
    Moderate k w (fun i => ∑ j ∈ Finset.range r, c j • M i ^ j) := by
  induction r with
  | zero => simpa using (zero (k := k) (w := w))
  | succ r ih => simp only [Finset.sum_range_succ]; exact ih.add ((h.power r).scale _)

end Moderate
end AbsoluteHodge.Bridge.OrbitFrame
