module
public import Bridge.ScreenPPCamera
public import OAI.NumberTheory.Transcendence.PeriodBounds.OrbitSpeed.MovingFrames
public import OAI.NumberTheory.Transcendence.IteratedPeriods.PolarizedFlagFrames

/-! Pointwise energy input for the moving flag on a disk. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.PP
open OAI.NumberTheory.Transcendence PeriodBounds FlagInterpolation TransverseCharts
open Filter Matrix SchwarzBounds Schanuel.MovingFlags LimitStates
open scoped Matrix.Norms.Frobenius Topology ContDiff
variable {I : Type} [Fintype I] [DecidableEq I]
    {p : I → ℤ} {g : Gauge I} {F : ℂ → Tape ℂ I}
    {Q : MumfordTate.Spec.Pairing I} {C : ℝ} {z : ℂ}

theorem steady_split [Schwarz] (h : Steady F p Q g C) (hz : z ∈ Metric.closedBall 0 1) :
    SchwarzBounds.Split p g z := by
  have reg : SchwarzBounds.Regular Q F z :=
    (h.normalized z hz).mono fun _ a => ⟨a.2.positive,a.1⟩
  exact (Schwarz.harmonic reg
    (show Ortho Q F p g z from ⟨(h.normalized z hz).mono fun _ a => a.2,
      (h.smooth z hz).of_le (by decide)⟩)).toSplit

lemma lowering_norm (h : Steady F p Q g C) (hz : z ∈ Metric.closedBall 0 1) :
    ‖theta p g z 1‖ ≤ C^2 := by
  have pos : 0 ≤ C := (norm_nonneg _).trans (h.inv z hz)
  have bd : ‖flat g z 1‖ ≤ C^2 := by
    rw [pow_two]
    exact (norm_mul_le _ _).trans (mul_le_mul (h.inv _ hz)
      (by simpa using h.rate z hz 1) (norm_nonneg _) pos)
  refine le_trans ?_ bd
  rw [frobenius_norm_def, frobenius_norm_def, ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow]
  refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_)
  rw [theta, shiftPart_apply]
  split
  · exact le_rfl
  · simp

variable [Digit] {A : Arena} {t : Therm} {P : PairGauge} {r : ℝ}

theorem steady_flex [Schwarz] (h : Steady F p Q g C) (hz : z ∈ Metric.closedBall 0 1)
    (f : ℤ → ComplexState A t Unit)
    (cost : ∀ i j, p i + 1 = p j → P.H (f (p i)) (f (p j)) ≤ r) :
    Vec.Flex P (f ∘ p) (C^2) r (Vec.left (fun w => (g w).val) z) := by
  have s := steady_split h hz
  refine ⟨theta p g z 1, ?_, lowering_norm h hz, ?_, ?_⟩
  · intro i
    simp [theta,shiftPart_apply]
  · intro i j e
    apply cost
    by_contra ne
    exact e (by rw [theta,shiftPart_apply,ite_eq_right (by omega)])
  · intro v
    refine ⟨head p g z v,⟨s.skew v,?_⟩,?_⟩
    · intro i j e
      apply congrArg f
      by_contra ne
      exact e (by rw [head,shiftPart_apply,ite_eq_right (by omega)])
    · rw [← s.hol, ← psi, ← s.decomp]
      rw [flat, Matrix.coe_units_inv]
      rfl

end AbsoluteHodge.Bridge.PP

