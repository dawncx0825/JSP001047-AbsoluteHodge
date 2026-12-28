module
public import Bridge.K1GridRealization

@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.K1
open OAI.NumberTheory.Transcendence PeriodBounds HodgeBounds AnnularComparison
open Schanuel.Circuit HodgeBounds.DiagramBounds FourierGates Schanuel.Presentation
attribute [local instance] gate_primed

/-- Finite presentations, restricted to the gate scales used by K1. -/
def GridPrinciple : Prop :=
  ∀ {k : ℝ} (c : GateScale k) {X : Safe c.fuel.C.mood} {C : Console c.fuel X}
    {b : PairedAnnuli} (u : C.Valid b), C.Exact → C.Aimed b → C.Stable b →
    (∀ l, Continuous (fun w => u.phase (fun _ => w) l)) → PhaseLimit u → GridRealization u

theorem mesh_of_grid (h : GridPrinciple) : MeshPrinciple := by
  intro k c X C b v he ha hs hc hl
  exact tests_of_grid v (h c v he ha hs hc hl)

end AbsoluteHodge.Bridge.K1

namespace AbsoluteHodge.Bridge.RankTest
open K1

theorem two_packets_of_grid (grid : GridPrinciple) (peaks : OneEarPeaks) :
    TwoPacketArithmetic := two_packets_of_mesh (mesh_of_grid grid) peaks

theorem absolute_of_grid (geo : CuspSpreading) (grid : GridPrinciple) (peaks : OneEarPeaks) :
    JSP001047 := absolute_of_two_packets geo (two_packets_of_grid grid peaks)

#print axioms two_packets_of_grid
#print axioms absolute_of_grid
#check two_packets_of_grid
#check absolute_of_grid
end AbsoluteHodge.Bridge.RankTest
