module
public import Bridge.K1MeshCalls
import OAI.NumberTheory.Transcendence.VolumeComparison.GateCompiler.Act
public import Bridge.K1FineMesh
import OAI.NumberTheory.Transcendence.PeriodBounds.CentroidCosts.GateCriteria

@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.K1
open OAI.NumberTheory.Transcendence PeriodBounds HodgeBounds AnnularComparison
open Schanuel.Circuit Schanuel.Presentation Schanuel.ShiftedLattice Schanuel.CAT VolumeComparison
open Filter Topology
open scoped unitInterval Matrix.Norms.L2Operator
attribute [local instance] gate_primed
variable {F : ThermalInput} {X : Safe F.C.mood} {D : Console F X}
    {b : PairedAnnuli} (v : D.Valid b)

theorem rim_volume (r : Bool) (z : F.ι → ℂ) (hz : ∀ i, z i ∈ b.shell) (t : I) :
    vol (v.value r z hz t) = 0 := by
  rw [Console.Valid.value,LatticeAction.vol_run,vol_chord,(v.good r).vol]
  simp [hallO]

theorem rim_strip (r : Bool) (θ : F.ι → Circle) :
    Strip (v.value r (fun i => outside b (θ i)) (fun _ => outside_mem _) 0)
      (hallO F.C X) (b.slip D.A / 2) := by
  let z := fun i => outside b (θ i)
  have hz : ∀ i, z i ∈ b.shell := fun _ => outside_mem _
  have hi (i) : ‖z i‖ = b.high := by simp [z,outside,abs_of_pos b.high_pos]
  let p := v.polished r
  rw [Console.Valid.value,chord_zero,PairedAnnuli.Polished.eval,Mov.run_toHatch]
  · apply Mov.act_hedge
    filter_upwards [p.bound] with i h
    have norm := h (z i) (hz i)
    rw [b.growth_outer _ (hi i)] at norm
    exact ⟨ValuationType.on_arch.mpr norm.1,ValuationType.on_arch.mpr norm.2⟩

theorem rim_zero (r : Bool) (θ : F.ι → Circle) :
    call (v.value r (fun i => outside b (θ i)) (fun _ => outside_mem _) 0)
      (v.value (!r) (fun i => outside b (θ i)) (fun _ => outside_mem _) 0)
      (b.slip D.A) = 0 := by
  have st := (rim_strip v (!r) θ).trans (rim_strip v r θ).symm
  rw [add_halves] at st
  exact gap_eq_zero.mpr st.1

#print axioms rim_zero
#print axioms rim_volume
end AbsoluteHodge.Bridge.K1
