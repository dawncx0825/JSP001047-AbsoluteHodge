module
public import Bridge.ScreenPPMargin
public import Bridge.WeightedExponential

/-! Conjugation by the monodromy exponential preserves negligibility of the analytic error. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.Disk.LineSource
open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems Puiseux HodgeBounds SchwarzBounds
open Matrix Filter PP Schanuel.MovingFlags LimitStates FlagInterpolation Topology
open scoped Matrix.Norms.Operator

variable {u : Ultrafilter ℕ} {k : LogScale u} {C K : ℝ} {n : Type} [Fintype n] [DecidableEq n]

theorem twist_error {D : Matrix n n ℂ} (hn : IsNilpotent D)
    {E : ℕ → Matrix n n ℂ} (hc : 0 < C) (θ : ℕ → ℝ)
    (he : ∀ᶠ i in u, ‖E i - 1‖ ≤ K * Real.exp (-(C * k.height i)))
    (F : Tape (UltraGerm u ℂ) n) :
    let A := OrbitFrame.variationExp u (ray k C θ) D
    ∃ M : Matrix n n (UltraGerm u ℂ), IsUnit M ∧
      push M (push A.val F) = push A.val (push (matrixGerm u E) F) ∧
      ∀ d, d < C → ∀ ξ r, MarginError k ξ d r (M - 1) := by
  intro A
  have hu : IsUnit (matrixGerm u E) := isUnit_flicker.mpr (residue_unit hc he)
  refine ⟨A.val * matrixGerm u E * A.inv,(A.isUnit.mul hu).mul (A⁻¹).isUnit,?_,?_⟩
  · rw [← push_mul,mul_assoc,A.inv_val,mul_one,push_mul]
  intro d hd ξ r
  rw [show A.val * matrixGerm u E * A.inv - 1 = A.val * (matrixGerm u E - 1) * A.inv by
    rw [mul_sub,mul_one,sub_mul,A.val_inv]]
  have hz := ray_mild (k := k) hc θ
  have hinv : k.log.All .mild A.inv := by
    have h := exp_mild (z := fun i => -ray k C θ i) hz.neg hn
    simp only [neg_smul] at h
    exact h
  exact (MarginError.mul' (exp_mild hz hn) (residue hc hd he ξ r)).mul hinv

end AbsoluteHodge.Bridge.Disk.LineSource
