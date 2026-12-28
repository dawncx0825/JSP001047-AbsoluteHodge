module
public import Bridge.K1Initial
public import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.Lift.TransportLeakageProofs
public import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.ShearCalibration.DoubleLeakageProofs

/-! The two lifted endpoints are hosted by the same coordinate model.
The cost estimate is normalized before the common tolerance is chosen. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.K1
open OAI.NumberTheory.Transcendence PeriodBounds HodgeBounds ShearCalibration Filter Arena
open SurfaceMetric SurfaceEnergy SurfaceEnergy.JetCost Schanuel Circuit Presentation
open scoped UpperHalfPlane Alphabet

private theorem twin_disks {U : TopologicalSpace.Opens ℂ} {a b : ℂ} {D E k : ℝ}
    (large : 1 < k) (gap : D + 2 ≤ E) (h : Edges U a b D k) :
    Twins U a b (-E*k) := by
  have pos := Real.exp_pos (-E*k)
  have sep : 2 * Real.exp (-E*k) < Real.exp (-D*k) := by
    have e : 2 ≤ Real.exp 1 := by linarith [Real.add_one_le_exp 1]
    refine (mul_le_mul_of_nonneg_right e pos.le).trans_lt ?_
    rw [← Real.exp_add, Real.exp_lt_exp]
    nlinarith [mul_le_mul_of_nonneg_right gap (by linarith : 0 ≤ k)]
  have lt : Real.exp (-E*k) < Real.exp (-D*k) := by linarith
  exact ⟨(Metric.closedBall_subset_ball lt).trans h.ball_left,
    (Metric.closedBall_subset_ball lt).trans h.ball_right,sep.trans_le h.sep⟩

set_option maxHeartbeats 1300000 in
theorem edge_transfer : EdgeTransferLaw := by
  intro digit vit D
  filter_upwards [eventually_ge_atTop (D+2)] with D' ge
  intro e he
  have rebate := Lift.Rebate.holds
  obtain ⟨K,hK,refund⟩ := Lift.Rebate.refund D D'
  let δ := min e (e/(2*K))
  have hd : 0 < δ := by unfold δ; positivity
  have pay : K * (2*δ) ≤ e := by
    rw [show K * (2*δ) = δ * (2*K) by ring]
    exact (le_div_iff₀ (by positivity : 0 < 2*K)).mp (min_le_right _ _)
  refine ⟨δ,hd,min_le_left _ _,?_⟩
  filter_upwards [eventually_gt_atTop (1:ℝ)] with k hk F policy laws temp eq η hη hδ
  have hk' : 1 < F.k := eq.symm ▸ hk
  have scale : Lift.Scale F := ⟨hk',temp.charge⟩
  intro X Y _ _ U p cof _ _ R τ a b edge n m hm small M written x y tab
  have tw := twin_disks hk' ge edge
  let d := Lift.beats F η n
  let ρ := fun γ => twin F n (τ γ)
  have tally := refund.pay scale hη (Lift.Rebate.beats_tuned scale hη n)
    cof (r := R) (x := a) (y := b) edge tw hm small
    (X := JointRegisters F X Y n) (ρ := ρ) (A := M) written
  have receipt := tally.bound AuxiliaryCompletion.hosted x.ample_cell y.ample_cell
    (f := fun γ => run (penNib F n (τ γ)) x)
    (g := fun γ => run (penNib F n (τ γ)) y)
    (fun _ => rfl) (fun _ => rfl)
  obtain ⟨_,_,_,amp⟩ := Amplification.holds
  refine ⟨ample_shell (amp _) x.ample_cell _, ample_shell (amp _) y.ample_cell _,
    tally.easy, ?_⟩
  refine (receipt.use (δ := 2*δ) (by linarith) ?_).trans
    (mul_le_mul_of_nonneg_right pay (uMac_pos hk' n).le)
  exact tab.trans_eq (by ring)
end AbsoluteHodge.Bridge.K1
