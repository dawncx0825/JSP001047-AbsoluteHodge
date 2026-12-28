module
public import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.AnnularComparison.AnnularTests
public import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.AnnularComparison.ConeRobustnessProof
import OAI.NumberTheory.Transcendence.PeriodBounds.CentroidCosts.GateStability
import OAI.NumberTheory.Transcendence.PeriodBounds.Crossing.CyclicCrossingProofs

/-! Tangent lower bound at the inner hitting probability in H.14.
Use the gate stability proof directly at its actual prerequisite. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.K1
open OAI.NumberTheory.Transcendence PeriodBounds HodgeBounds AnnularComparison
open Schanuel.Circuit Schanuel.Presentation Schanuel.CAT
open scoped unitInterval

theorem gate_primed : Primed := by
  let := OperatorBounds.holds
  exact Primed.of_prerequisites

attribute [local instance] gate_primed

theorem root_tangent {F : ThermalInput} {X : Safe F.C.mood} {D : Console F X}
    {b : PairedAnnuli} (v : D.Valid b) (aim : D.Aimed b) :
    b.h * D.dtan ≤ dist (v.root false) (v.root true) := by
  let g := fun r => (v.polished r).eval (fun _ => b.root)
    (fun _ => b.domain_subset_shell b.root_mem)
  have eq (r : Bool) : Accurate F X (g r).mat (D.perm r) := by
    have e : (g r).mat = fun i => (D.u r i b.root).val :=
      funext fun i => (v.polished r).eval_mat _ _ i
    rw [e]
    exact aim r
  let o := hallO F.C X
  let h : I := ⟨b.h,b.h_pos.le,b.h_lt.le⟩
  have step (r : Bool) :
      v.root r = chord o (run (g r) (D.input r).x) h := by
    change run (g r) (chord o (D.input r).x h) = _
    rw [((eq r).unchanged.iso).map_chord, (eq r).unchanged.fixes]
  rw [step,step]
  unfold Console.dtan Console.ideal
  rw [(eq false).unchanged.congr (eq true).unchanged]
  exact tangent_le_chord _ _ _ h

#print axioms gate_primed
#print axioms root_tangent
end AbsoluteHodge.Bridge.K1
