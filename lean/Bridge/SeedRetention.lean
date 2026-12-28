module
public import OAI.NumberTheory.Transcendence.PeriodBounds.ReturnBounds.Bounds
public import OAI.NumberTheory.Transcendence.PeriodBounds.ReturnBounds.ScaleArithmetic
public import OAI.NumberTheory.Transcendence.PeriodBounds.ReturnBounds.Heights.Scale

/-! A uniform gap forces each fixed polynomial relation to hold on the entire
nearby sheet. The estimate is uniform in the point of the varying disk. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.SeedRetention
open Filter MvPolynomial Real OAI.NumberTheory.Transcendence.PeriodBounds.ReturnBounds
variable {ι : Type} [Fintype ι] {x : ι → ℂ} {s : Stage} {err : ℕ → ℝ}

theorem diff (P : MvPolynomial ι ℂ) :
    DifferentiableAt ℂ (fun y : ι → ℂ => eval y P) x := by
  induction P using MvPolynomial.induction_on with
  | C a => simp only [eval_C]; exact differentiableAt_const _
  | add p q hp hq => simp only [map_add]; exact hp.add hq
  | mul_X p i hp =>
    simp only [map_mul,eval_X]
    exact hp.mul (differentiableAt_apply i _)

theorem small (P : MvPolynomial ι ℂ) (hP : eval x P = 0)
    (he : s.Faint err) {β : ℝ} (hb : β < 1) :
    ∀ᶠ n in atTop, ∀ y : ι → ℂ, ‖y - x‖ ≤ err n →
      ‖eval y P‖ < exp (-(s.k n ^ β)) := by
  obtain ⟨C,hC,h⟩ := (diff (x := x) P).isBigO_sub.exists_pos
  obtain ⟨r,hr,hd⟩ := Metric.mem_nhds_iff.mp h.bound
  filter_upwards [he.tendsto.eventually (gt_mem_nhds hr),
    ((s.little_const C).faint_mul he).lt hb] with n hn hn'
  intro y hy
  have hxy : y ∈ Metric.ball x r := by
    rw [Metric.mem_ball,dist_eq_norm]; exact hy.trans_lt hn
  have ha : ‖eval y P - eval x P‖ ≤ C * ‖y-x‖ := hd hxy
  rw [hP,sub_zero] at ha
  exact ha.trans_lt (((mul_le_mul_of_nonneg_left hy hC.le).trans (le_abs_self _)).trans_lt hn')

end AbsoluteHodge.Bridge.SeedRetention
