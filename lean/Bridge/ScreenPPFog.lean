module
public import Bridge.ScreenPPLive
public import Bridge.ScreenPPLip
public import OAI.NumberTheory.Transcendence.PeriodBounds.FlagInterpolation.ErrorBounds
public import OAI.NumberTheory.Transcendence.Shared.Grid.Matrix

/-! Along the normalized strip, nilpotent exponentials have polynomial growth in the logarithmic height. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.Disk.LineSource
open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems Puiseux HodgeBounds SchwarzBounds
open Matrix Filter PP Schanuel.MovingFlags LimitStates FlagInterpolation Topology
open scoped Matrix.Norms.Operator
variable {u : Ultrafilter ℕ} {k : LogScale u} {C : ℝ} {n : Type} [Fintype n] [DecidableEq n]

def ray (k : LogScale u) (C : ℝ) (θ : ℕ → ℝ) (i : ℕ) := strip (sectorW (C * k.height i) (θ i))

lemma ray_mild (hc : 0 < C) (θ : ℕ → ℝ) : k.log.Mild (seqGerm u (ray k C θ)) := by
  refine ⟨2,by norm_num, (k.bound_log _ _).mpr ?_⟩
  let b := C / (2*Real.pi)
  filter_upwards [k.grows.eventually (eventually_ge_atTop (b+1))] with i h
  let v := sectorW (C * k.height i) (θ i)
  have eq : v.im = b*k.height i := by
    change C * k.height i / (2*Real.pi) = _
    unfold b
    ring
  have hb : 0 < b := by unfold b; positivity
  have hi : 0 ≤ k.height i := by linarith
  have he := norm_sub_le (strip v - Complex.I * v.im) (-(Complex.I * v.im))
  rw [sub_neg_eq_add,sub_add_cancel,norm_neg,norm_mul,Complex.norm_I,one_mul,
    Complex.norm_real,eq,Real.norm_of_nonneg (mul_nonneg hb.le hi)] at he
  apply he.trans
  rw [Real.rpow_two]
  have hdist := strip_dist v; rw [eq] at hdist
  nlinarith [mul_le_mul_of_nonneg_right h hi]

lemma exp_mild {z : ℕ → ℂ} (hz : k.log.Mild (seqGerm u z)) {D : Matrix n n ℂ}
    (hn : IsNilpotent D) :
    k.log.All .mild (matrixGerm u (fun i => NormedSpace.exp (z i • D))) := by
  let A := fun i => z i • D
  have ha : k.log.All .mild (matrixGerm u A) := by
    unfold A
    rw [matrixGerm_smul u (fun _ => D) z]
    intro i j
    exact hz.mul (k.log.sub_const (D i j)).isMild
  have hp (r : ℕ) : k.log.All .mild (matrixGerm u fun i => A i ^ r) := by
    induction r with
    | zero => simp only [pow_zero,matrixGerm_one]; exact LogScale.All.sub_one.toMild
    | succ r ih => simp only [pow_succ,matrixGerm_mul]; exact ih.mul ha
  have hs (r : ℕ) : k.log.All .mild
      (matrixGerm u fun i => ∑ j ∈ Finset.range r, (j.factorial : ℂ)⁻¹ • (A i) ^ j) := by
    induction r with
    | zero => simp only [Finset.range_zero, Finset.sum_empty,matrixGerm_zero]; exact .zero
    | succ r ih =>
      simp only [Finset.sum_range_succ,matrixGerm_add]
      apply ih.add
      rw [matrixGerm_smul u (fun i => A i ^ r) (fun _ => (r.factorial : ℂ)⁻¹)]
      intro i j
      exact (k.log.sub_const (r.factorial : ℂ)⁻¹).isMild.mul (hp r i j)
  obtain ⟨r,hr⟩ := hn
  simp_rw [fun i => Grid.exp_of_pow_zero ℂ (show (z i • D)^r = 0 by rw [smul_pow,hr,smul_zero])]
  exact hs r

end AbsoluteHodge.Bridge.Disk.LineSource
