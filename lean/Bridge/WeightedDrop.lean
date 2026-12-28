module
public import Bridge.WeightedExponential
public import OAI.NumberTheory.Transcendence.Shared.Grid.Matrix
public import OAI.NumberTheory.Transcendence.Groups.Structure.NilExp
/-! A logarithm lowering weights by two absorbs a linearly growing argument. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.OrbitFrame
open Matrix Filter
open OAI.NumberTheory.Transcendence Schanuel.MovingFlags Groups PeriodBounds.FlagInterpolation
variable {n : Type} [Fintype n] [DecidableEq n] {u : Ultrafilter ℕ}
    {k : LogScale u} {w : n → ℤ} {M N : ℕ → Matrix n n ℂ}


variable {D : Matrix n n ℂ} {z : ℕ → ℂ}


theorem absorb (k : LogScale u) (z : ℕ → ℂ) (C : ℝ)
    (h : ∀ᶠ i in u, ‖z i‖ ≤ C * k.height i) :
    k.log.Sub (k.log.shade 1 * seqGerm u z) := by
  change k.log.Sub (seqGerm u (fun i => (Real.exp (-1 * Real.log (k.height i)) : ℂ) * z i))
  apply k.log.sub_of_bounded C
  filter_upwards [h,k.grows.eventually (eventually_gt_atTop 0)] with i hi pos
  rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg (Real.exp_pos _).le,neg_one_mul,
    Real.exp_neg,Real.exp_log pos]
  exact (inv_mul_le_iff₀ pos).mpr (by rwa [mul_comm])

def Drops (D : Matrix n n ℂ) (w : n → ℤ) : Prop :=
  ∀ i j, D i j ≠ 0 → w i + 2 ≤ w j

theorem Drops.moderate (h : Drops D w) (k : LogScale u) {C : ℝ}
    (hz : ∀ᶠ i in u, ‖z i‖ ≤ C * k.height i) : Moderate k w (fun i => z i • D) := by
  unfold Moderate
  rw [matrixGerm_smul u (fun _ => D) z]
  intro i j
  rw [turn_apply,Matrix.smul_apply,smul_eq_mul,matrixGerm_apply]
  by_cases e : D i j = 0
  · simp only [e,show seqGerm u (fun _ => (0 : ℂ)) = 0 by rfl,mul_zero]
    exact k.log.good_zero
  let a := ((w j : ℝ) - w i) / 2
  have le : 1 ≤ a := by
    have hw : (w i : ℝ) + 2 ≤ w j := by exact_mod_cast h i j e
    unfold a
    linarith
  have g : k.log.Sub (k.log.shade (a-1)) := by
    rcases le.eq_or_lt with eq|lt
    · rw [← eq,sub_self,LogScale.shade_zero]
      exact k.log.sub_one
    exact (k.log.low_shade (sub_pos.mpr lt)).toSub
  have r : k.log.shade a = k.log.shade (a-1) * k.log.shade 1 := by
    rw [← LogScale.shade_add,sub_add_cancel]
  rw [r,← mul_assoc,mul_assoc (k.log.shade (a-1)) (k.log.shade 1)]
  exact (g.mul (absorb k z C hz)).mul (k.log.sub_const (D i j))

end AbsoluteHodge.Bridge.OrbitFrame
