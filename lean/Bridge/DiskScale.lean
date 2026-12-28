module
public import Bridge.DiskLowering
public import OAI.NumberTheory.Transcendence.PeriodBounds.FlagInterpolation.Interpolation.EnergyRecovery

@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.PP
open OAI.NumberTheory.Transcendence.PeriodBounds
open OAI.NumberTheory.Transcendence.Schanuel.MovingFlags
open Filter LimitStates FlagInterpolation TransverseCharts Station Metric MeasureTheory SurfaceEnergy
open scoped Matrix.Norms.Frobenius Topology ContDiff Alphabet

variable [Digit] [Arena.Facts] {Ω I : Type} {B : Batch Ω} [B.VanishingBatch]
    [∀ i, (B.arena i).Spry] {t : Therm} {S : Station B t} {P : PairGauge} {σ : ℕ → ℝ}
    [Fintype I] [DecidableEq I] {p : I → ℤ} {g : Ω → SchwarzBounds.Gauge I}
    {F : Ω → ℂ → Tape ℂ I}

omit [Arena.Facts] [B.VanishingBatch] [∀ i, (B.arena i).Spry] in
lemma rescale_energy {r J : Ω → ℝ} {A : ℝ}
    (lim : Tendsto (fun u => S.K.height u / Real.log (S.K.height u) * r u) B.U (𝓝 0))
    (hj : ∀ᶠ u in B.U, 0 ≤ J u ∧ J u ≤ A * r u) :
    Tendsto (fun u => S.K.height u * (J u / unitScale S u ^ 2)) B.U (𝓝 0) := by
  have b := lim.mul_const (A / t.width^2)
  rw [zero_mul] at b
  have q := S.K.grows.eventually (eventually_ge_atTop 1)
  refine squeeze_zero' ?_ ?_ b
  · filter_upwards [q,hj] with u h e
    exact mul_nonneg (zero_le_one.trans h) (div_nonneg e.1 (sq_nonneg _))
  filter_upwards [q,hj] with u h e
  refine le_trans (mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_right e.2 (sq_nonneg _)) (zero_le_one.trans h)) ?_
  dsimp only [unitScale]
  rw [mul_pow,Real.sq_sqrt (Real.log_nonneg h)]
  simp only [div_eq_mul_inv,mul_inv]
  exact le_of_eq (by ring)

omit [B.VanishingBatch] [∀ i, (B.arena i).Spry] [DecidableEq I] in
lemma rescale_lip (s : S.Pitched P σ) {x : ∀ u, ℂ → ComplexState (B.arena u) t I}
    {C : ℝ} (hx : ∀ᶠ u in B.U,
      LipschitzOnWith (2 * Real.exp (σ (Nat.card I) * S.K.height u) * C^2).toNNReal
        (x u) (closedBall 0 1)) :
    ∃ a : ℝ, ∀ᶠ u in B.U, ∀ z ∈ closedBall 0 1, ∀ w ∈ closedBall 0 1,
      dist (x u z) (x u w) / unitScale S u ≤ Real.exp (a * S.K.height u) * dist z w := by
  have grow : Tendsto (unitScale S) B.U atTop :=
    (Real.tendsto_sqrt_atTop.comp (Real.tendsto_log_atTop.comp S.K.grows)).atTop_mul_const s.width
  refine ⟨σ (Nat.card I) + 2*C^2,?_⟩
  filter_upwards [hx,grow.eventually (eventually_ge_atTop 1),
    S.K.grows.eventually (eventually_ge_atTop 1)] with u h hu h1
  intro z hz w hw
  refine (div_le_self dist_nonneg hu).trans ((h.dist_le_mul _ hz _ hw).trans ?_)
  apply mul_le_mul_of_nonneg_right _ dist_nonneg
  rw [Real.coe_toNNReal _ (by positivity),add_mul,Real.exp_add,mul_comm 2 (Real.exp _),mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
  exact le_trans (le_mul_of_one_le_right (by positivity) h1)
    (le_trans (le_add_of_nonneg_right zero_le_one) (Real.add_one_le_exp _))

end AbsoluteHodge.Bridge.PP
