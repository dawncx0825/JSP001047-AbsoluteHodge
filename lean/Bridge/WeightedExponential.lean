module
public import Bridge.WeightedGrowth
public import OAI.NumberTheory.Transcendence.Shared.Grid.Matrix
public import OAI.NumberTheory.Transcendence.Groups.Structure.NilExp
/-! Exponentials of nilpotent matrices and their inverses. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.OrbitFrame
open Matrix Filter
open OAI.NumberTheory.Transcendence Schanuel.MovingFlags Groups PeriodBounds.FlagInterpolation
variable {n : Type} [Fintype n] [DecidableEq n] {u : Ultrafilter ℕ}
    {k : LogScale u} {w : n → ℤ} {M N : ℕ → Matrix n n ℂ}


variable {D : Matrix n n ℂ} {z : ℕ → ℂ}

def variationExp (u : Ultrafilter ℕ) (z : ℕ → ℂ) (D : Matrix n n ℂ) :
    GL n (UltraGerm u ℂ) where
  val := matrixGerm u (fun i => NormedSpace.exp (z i • D))
  inv := matrixGerm u (fun i => NormedSpace.exp (-(z i • D)))
  val_inv := by
    rw [← matrixGerm_mul]
    refine (matrixGerm_congr (N := fun _ => 1) (Eventually.of_forall fun i => ?_)).trans (matrixGerm_one _)
    rw [← Matrix.exp_add_of_commute _ _ (Commute.refl (z i • D)).neg_right,add_neg_cancel,NormedSpace.exp_zero]
  inv_val := by
    rw [← matrixGerm_mul]
    refine (matrixGerm_congr (N := fun _ => 1) (Eventually.of_forall fun i => ?_)).trans (matrixGerm_one _)
    rw [← Matrix.exp_add_of_commute _ _ (Commute.refl (z i • D)).neg_left,neg_add_cancel,NormedSpace.exp_zero]

theorem Moderate.exponential (h : Moderate k w M) (nil : ∀ i, IsNilpotent (M i)) :
    Moderate k w (fun i => NormedSpace.exp (M i)) := by
  simp_rw [fun i => Grid.exp_of_pow_zero ℂ (isNilpotent_iff_pow_card.mp (nil i))]
  exact h.series (fun i => (i.factorial : ℂ)⁻¹) _

theorem bounded_variation (h : Moderate k w (fun i => z i • D)) (nil : IsNilpotent D) :
    BoundedChange k w (variationExp u z D) := by
  have n (i) : IsNilpotent (z i • D) := nil.smul _
  refine ⟨h.exponential n,?_⟩
  have g := h.scale (-1)
  simp only [neg_one_smul] at g
  exact g.exponential (fun i => (n i).neg)

end AbsoluteHodge.Bridge.OrbitFrame
