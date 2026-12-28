module
public import Bridge.DiskEstimates
public import OAI.NumberTheory.Transcendence.PeriodBounds.FlagInterpolation.Interpolation.EnergyRecovery

@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.PP
open OAI.NumberTheory.Transcendence.PeriodBounds
open OAI.NumberTheory.Transcendence.Schanuel.MovingFlags
open SchwarzBounds Filter LimitStates FlagInterpolation TransverseCharts Station Metric MeasureTheory SurfaceEnergy
open scoped Matrix.Norms.Frobenius Topology ContDiff Alphabet

variable [Digit] [Arena.Facts] {Ω I : Type} {B : Batch Ω} [B.VanishingBatch]
    [∀ i, (B.arena i).Spry] {t : Therm} {S : Station B t} {P : PairGauge} {σ : ℕ → ℝ}
    [Fintype I] [DecidableEq I] {p : I → ℤ} {g : Ω → SchwarzBounds.Gauge I}
    {F : Ω → ℂ → Tape ℂ I}

omit [Digit] [Arena.Facts] in
lemma entry_frob_sq (A : Matrix I I ℂ) (i j : I) : ‖A i j‖^2 ≤ ‖A‖^2 := by
  rw [Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow, Real.sq_sqrt (by positivity)]
  simp only [Real.rpow_two]
  exact le_trans (Finset.single_le_sum (f := fun k => ‖A i k‖^2)
    (fun _ _ => sq_nonneg _) (Finset.mem_univ j))
    (Finset.single_le_sum (f := fun k => ∑ l, ‖A k l‖^2)
      (fun _ _ => Finset.sum_nonneg (fun _ _ => sq_nonneg _)) (Finset.mem_univ i))

omit [B.VanishingBatch] [∀ i, (B.arena i).Spry] in
theorem camera_lowering (s : S.Pitched P σ) (hp : InScale S.N p) (cam : Camera B.U F p g)
    (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ u in B.U, ∀ z ∈ closedBall 0 1, ∀ i j : I, p i + 1 = p j →
      (S.K.height u / Real.log (S.K.height u)) *
        |‖flat (g u) z 1 i j‖ ^ 2 *
          P.H (S.W.raw (p i, -p i) u) (S.W.raw (p j, -p j) u)| < ε := by
  obtain ⟨C,hc⟩ := cam
  obtain ⟨r,hr,env,lim⟩ := edge_envelope s hp
  have tend := lim.mul_const ((C^2)^2)
  rw [zero_mul] at tend
  filter_upwards [hc,tend.eventually (gt_mem_nhds he),S.K.grows (eventually_ge_atTop 1)]
    with u h hu h1
  obtain ⟨Q,h⟩ := h
  intro z hz i j _
  have hC : 0 ≤ C := (norm_nonneg _).trans (h.inv z hz)
  have b : ‖flat (g u) z 1‖ ≤ C^2 := by
    rw [pow_two]
    exact (norm_mul_le _ _).trans (mul_le_mul (h.inv _ hz)
      (by simpa using h.rate z hz 1) (norm_nonneg _) hC)
  refine lt_of_le_of_lt ?_ hu
  rw [abs_mul, abs_of_nonneg (sq_nonneg _),mul_assoc,mul_comm (r u)]
  refine mul_le_mul_of_nonneg_left (mul_le_mul ?_ (env u i j ‹_›)
    (abs_nonneg _) (sq_nonneg _)) (div_nonneg (zero_le_one.trans h1) (Real.log_nonneg h1))
  exact (entry_frob_sq _ _ _).trans (pow_le_pow_left₀ (norm_nonneg _) b _)

end AbsoluteHodge.Bridge.PP
