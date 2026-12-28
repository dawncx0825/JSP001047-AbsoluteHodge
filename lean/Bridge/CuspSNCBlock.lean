module
public import Bridge.CuspPowerLipschitz
public import Bridge.CuspLogRamp
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import OAI.NumberTheory.Transcendence.Geo.Analytic.Chart

/-! A smooth bounded Lipschitz displacement collapsing all active
coordinate hyperplanes at once. No derivatives of cutoffs between
different strata enter the argument. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.Disk.Shore.SNC
open OAI.NumberTheory.Transcendence Analytic
open Set Filter Metric Topology
open scoped ContDiff NNReal
set_option maxHeartbeats 2400000

structure Motion (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  v : E → E
  sm : ContDiff ℝ ∞ v
  K : ℝ≥0
  bd : ∀ z, ‖v z‖ ≤ K
  lip : LipschitzWith K v

def clip (z : ℂ) : ℂ := Real.smoothTransition (2-‖z‖^2) • z

theorem clip_small {z : ℂ} (hz : ‖z‖ ≤ 1) : clip z = z := by
  have h : 1 ≤ 2-‖z‖^2 := by nlinarith [norm_nonneg z]
  rw [clip,Real.smoothTransition.one_of_one_le h,one_smul]

theorem clip_sm : ContDiff ℝ ∞ clip := Real.smoothTransition.contDiff.comp
  (contDiff_const.sub (contDiff_norm_sq ℝ)) |>.smul contDiff_id

theorem clip_compact : HasCompactSupport clip := by
  apply HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 2)
  intro z hz
  by_contra h
  have e : 2 < ‖z‖ := by simpa [mem_closedBall] using h
  exact hz (by rw [clip,Real.smoothTransition.zero_of_nonpos (by nlinarith),zero_smul])

variable (I : Type) [Fintype I] (n : ℕ)
abbrev Block := (I → ℂ) × Cn n

def vector (z : Block I n) : Block I n := (fun i => clip (z.1 i),0)

theorem vector_motion : ∃ M : Motion (Block I n), M.v = vector I n := by
  obtain ⟨K,hK⟩ := ContDiff.lipschitzWith_of_hasCompactSupport clip_compact clip_sm (by simp)
  obtain ⟨D,hD⟩ := clip_compact.exists_bound_of_continuous clip_sm.continuous
  let B : ℝ≥0 := max K D.toNNReal
  have k : K ≤ B := le_max_left _ _
  have b : D ≤ (B:ℝ) := Real.le_coe_toNNReal D |>.trans
    (NNReal.coe_le_coe.mpr (le_max_right _ _))
  refine ⟨⟨vector I n,?_,B,?_,?_⟩,rfl⟩
  · exact (contDiff_pi.mpr (fun i => clip_sm.comp ((contDiff_apply ℝ ℂ i).comp
      contDiff_fst))).prodMk contDiff_const
  · intro z
    rw [vector,Prod.norm_def,norm_zero,max_le_iff]
    exact ⟨(pi_norm_le_iff_of_nonneg B.coe_nonneg).mpr (fun i => (hD _).trans b),B.coe_nonneg⟩
  · apply LipschitzWith.of_dist_le_mul
    intro z y
    rw [vector,vector,Prod.dist_eq,dist_self,max_le_iff]
    have p := mul_nonneg B.coe_nonneg (dist_nonneg (x := z) (y := y))
    refine ⟨(dist_pi_le_iff p).mpr (fun i => ?_),p⟩
    exact (hK.dist_le_mul _ _).trans (mul_le_mul (NNReal.coe_le_coe.mpr k)
      ((dist_le_pi_dist _ _ i).trans (by rw [Prod.dist_eq];exact le_max_left _ _))
      dist_nonneg B.coe_nonneg)

def blockMotion : Motion (Block I n) := (vector_motion I n).choose

theorem blockMotion_v : (blockMotion I n).v = vector I n := (vector_motion I n).choose_spec

#print axioms blockMotion_v
end AbsoluteHodge.Bridge.Disk.Shore.SNC
