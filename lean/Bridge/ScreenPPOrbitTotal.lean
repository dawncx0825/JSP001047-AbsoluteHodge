module
public import Bridge.ScreenPPOrbitScore
import OAI.NumberTheory.Transcendence.MumfordTate.Spec.RJordan

/-! Adapted bases have total weight zero by comparison with a Jordan basis for the nilpotent logarithm. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.Disk.LineSource
open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems SchwarzBounds
open Matrix Filter PP Schanuel.MovingFlags LimitStates FlagInterpolation Topology
open OrbitFrame ArithmeticOrbits IteratedPeriods.Monodromy MumfordTate.Spec
attribute [local instance] binary
variable {W : Hall} {s : LineSource W}

lemma orbit_total {T : s.C.TangentialMarking} {U : HodgeSystem 2 W s.I}
    (h : T.Tuning 0 s.V U) {w : s.I → ℤ} (a : AdaptedWeight (U.fiber W.zero) w) :
    ∑ i, w i = 0 := by
  let N := logarithm (T.monC s.V)
  obtain ⟨J,_⟩ := exists_standard (logarithm_nil (T.monC s.V))
  have e (i : ℤ) : (U.fiber W.zero).W i = mw N i := by
    rw [(h.limit W.zero).weight,sub_zero]
  apply le_antisymm
  · obtain ⟨σ,hσ⟩ := perm_ne_zero J.unit
    have le (i) : w (σ i) ≤ J.w i := by
      have p := J.col i
      rw [← e,adapted_level a] at p
      exact le_of_not_gt (fun lt => hσ i (mem_std.mp p _ (neg_lt_neg lt)))
    have q := Finset.sum_le_sum (s := Finset.univ) (fun i _ => le i)
    rwa [Equiv.sum_comp σ,J.sum] at q
  · obtain ⟨σ,hσ⟩ := perm_ne_zero (Matrix.isUnit_nonsing_inv_iff.mpr J.unit)
    have le (i) : J.w (σ i) ≤ w i := by
      have p := adapted_column a i
      rw [e] at p
      by_contra! lt
      have q := J.compat.mp p (σ i) lt
      rw [mulVec_single_one] at q
      exact hσ i q
    have q := Finset.sum_le_sum (s := Finset.univ) (fun i _ => le i)
    rwa [Equiv.sum_comp σ,J.sum] at q

end AbsoluteHodge.Bridge.Disk.LineSource
