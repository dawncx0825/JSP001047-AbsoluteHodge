module
public import Bridge.ScreenPPLocal
import OAI.NumberTheory.Transcendence.MumfordTate.Spec.VDisc

/-! Normalize small holomorphic motions in a unitary basis and control their derivatives uniformly on the inner disk. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.PP
open OAI.NumberTheory.Transcendence
open MumfordTate.Spec MumfordTate.Spec.Pairing Matrix Filter Topology Metric OAI.Analysis
open IteratedPeriods MumfordTate.H.VHS
open PeriodBounds PeriodBounds.FlagInterpolation.TransverseCharts
open scoped Matrix.Norms.Frobenius ContDiff

variable {n : Type} [DecidableEq n] [Fintype n]

set_option backward.isDefEq.respectTransparency false in
theorem steady_radius (p : n → ℤ) :
    ∃ C r : ℝ, 0 < r ∧
      ∀ (U : Mat n), IsUnit U → U⁻¹ = Uᴴ → ‖U‖ ≤ Nat.card n →
      ∀ (A : ℂ → Mat n) (F : ℂ → Filtration n),
        (∀ w ∈ closedBall (0:ℂ) 2,
          AnalyticAt ℂ A w ∧ ‖A w - 1‖ < r ∧ Horizontal F w ∧
          push U (push (A w) (standardFiltration p)) = F w) →
        ∃ g B, Steady F p B g C := by
  obtain ⟨σ,C,r,hC,hr,u,a⟩ := local_polarized p
  refine ⟨(Nat.card n:ℝ)*C,min 1 r,lt_min one_pos hr,?_⟩
  intro U hu inv size A F h
  obtain ⟨B,fr⟩ := choose_pairing p hu inv
  let g : SchwarzBounds.Gauge n := fun z => (hu.mul (u (A z))).unit
  have val z : (g z).val = U * σ (A z) := rfl
  have inside z (hz : z ∈ closedBall (0:ℂ) 1) : z ∈ closedBall (0:ℂ) 2 :=
    closedBall_subset_closedBall (by norm_num) hz
  have hol z (hz : z ∈ closedBall (0:ℂ) 1) : ContDiffAt ℝ ∞ (σ ∘ A) z := by
    obtain ⟨ha,hs,_⟩ := h z (inside z hz)
    exact (a _ (lt_min_iff.mp hs).2).1.comp z (ha.restrictScalars (𝕜 := ℝ)).contDiffAt
  refine ⟨g,B,?_⟩
  constructor
  · intro z hz
    exact contDiffAt_const.mul (hol z hz)
  · intro z hz
    have disk : z ∈ ball (0:ℂ) 2 := closedBall_subset_ball (by norm_num) hz
    filter_upwards [isOpen_ball.mem_nhds disk] with w hw
    obtain ⟨_,hs,ho,eq⟩ := h w (ball_subset_closedBall hw)
    exact ⟨ho,eq ▸ fr.compose_standard (a _ (lt_min_iff.mp hs).2).2.2.2.2⟩
  · intro z hz
    have bound := (a _ (lt_min_iff.mp (h z (inside z hz)).2.1).2).2.1
    rw [val]
    exact (frobenius_norm_mul ..).trans (mul_le_mul size bound (norm_nonneg _) (by positivity))
  · intro z hz
    have bound := (a _ (lt_min_iff.mp (h z (inside z hz)).2.1).2).2.2.1
    change ‖(↑(g z)⁻¹ : Mat n)‖ ≤ _
    rw [GeneralLinearGroup.coe_inv,val,Matrix.mul_inv_rev,inv,mul_comm]
    exact (frobenius_norm_mul ..).trans
      (mul_le_mul bound ((frobenius_norm_conjTranspose U).trans_le size) (norm_nonneg _) hC.le)
  · intro z hz v
    obtain ⟨ha,hs,_⟩ := h z (inside z hz)
    have D := a _ (lt_min_iff.mp hs).2
    have b := cauchy_unit (A := A) (fun w hw =>
      ⟨(h w hw).1,(lt_min_iff.mp (h w hw).2.1).1.le⟩) hz v
    have dd : ‖fderiv ℝ (σ ∘ A) z v‖ ≤ C * ‖v‖ := by
      rw [fderiv_comp z (D.1.differentiableAt (by simp))
        (ha.restrictScalars (𝕜 := ℝ)).differentiableAt,ContinuousLinearMap.comp_apply]
      exact ((fderiv ℝ σ (A z)).le_opNorm _).trans
        (mul_le_mul D.2.2.2.1 b (norm_nonneg _) hC.le)
    change ‖fderiv ℝ (fun w => U * (σ ∘ A) w) z v‖ ≤ _
    rw [fderiv_const_mul ((hol z hz).differentiableAt (by simp)), mul_assoc]
    change ‖U * fderiv ℝ (σ ∘ A) z v‖ ≤ _
    exact (frobenius_norm_mul ..).trans (mul_le_mul size dd (norm_nonneg _) (by positivity))

end AbsoluteHodge.Bridge.PP
