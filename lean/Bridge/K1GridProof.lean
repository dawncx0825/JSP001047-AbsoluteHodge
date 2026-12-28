module
public import Bridge.K1GridGate

@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.K1.Grid
open OAI.NumberTheory.Transcendence PeriodBounds HodgeBounds AnnularComparison
open Schanuel Schanuel.Circuit Schanuel.Presentation Schanuel.ShiftedLattice Schanuel.CAT
open TensorArrays Filter Topology Matrix
open scoped unitInterval
attribute [local instance] gate_primed
set_option maxHeartbeats 1400000
variable {b : PairedAnnuli} {F : ThermalInput} {X : Safe F.C.mood}

theorem realize {D : Console F X} (v : D.Valid b) : GridRealization v := by
  intro r s _ δ _
  apply Eventually.frequently
  refine Eventually.of_forall fun p => ?_
  obtain ⟨P,h⟩ := two_sides v p δ r s
  refine ⟨P.cost,Eventually.of_forall P.dsh,?_,?_,?_⟩
  · exact h _ (fun _ => b.domain_subset_shell b.root_mem) (rootTime b) (fun _ => b.depth_root)
  · intro θ
    have inner := h (fun i => b.phase (θ i)) (fun _ => b.phase_mem _) 1 (fun _ => b.depth_phase _)
    simpa only [show ((1 : I) : ℝ) = 1 from rfl,one_mul,sub_self,zero_mul,add_zero] using inner
  · intro θ
    have hd (i) : b.depth (outside b (θ i)) = 0 :=
      b.depth_high (by simp [outside,abs_of_pos b.high_pos])
    have outer := h (fun i => outside b (θ i)) (fun _ => outside_mem _) 0 hd
    simpa only [show ((0 : I) : ℝ) = 0 from rfl,zero_mul,sub_zero,one_mul,zero_add] using outer

theorem grid_principle : GridPrinciple := by
  intro _ _ _ _ _ v _ _ _ _ _
  exact realize v

open AbsoluteHodge.Bridge.RankTest

theorem arithmetic_of_peaks (peaks : OneEarPeaks) : TwoPacketArithmetic :=
  two_packets_of_grid grid_principle peaks

theorem absolute_of_peaks (geo : CuspSpreading) (peaks : OneEarPeaks) :
    JSP001047 := absolute_of_grid geo grid_principle peaks

#print axioms realize
#print axioms grid_principle
#print axioms arithmetic_of_peaks
#print axioms absolute_of_peaks
#check grid_principle
#check absolute_of_peaks
end AbsoluteHodge.Bridge.K1.Grid
