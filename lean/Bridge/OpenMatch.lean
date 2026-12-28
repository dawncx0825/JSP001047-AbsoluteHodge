module
public import Bridge.CuspTubeRead
public import OAI.NumberTheory.Transcendence.Geo.Betti.Tautness
public import Bridge.CuspCompactSupport

/-! Smooth comparison can be performed on an open neighborhood of the
boundary, with no manifold structure on the boundary itself. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.Disk.Shore.Compact
open OAI.NumberTheory.Transcendence Analytic Form Betti
open Filter Set Topology
open TopologicalSpace (MetrizableSpace)
set_option maxHeartbeats 2000000
variable {X Y : Type} [TopologicalSpace X] [Plots X] [TopologicalSpace Y] [Plots Y]
    {i : ℤ} {B V W : Set X} {U : Set Y} {S : Set U} {a : Form Y} {α : Form X}

def sidePull (s : B ⊆ V) (i : ℤ) : subH ℂ V i →ₗ[ℂ] subH ℂ B i :=
  relPullH ℂ (subVal B) (subVal V) (.id X) (subIncl s) rfl i

theorem sidePull_trans (s : B ⊆ V) (t : V ⊆ W) (z : subH ℂ W i) :
    sidePull s i (sidePull t i z) = sidePull (s.trans t) i z :=
  relPullH_comp_apply ℂ (subVal B) (subVal V) (.id X) (subIncl s) rfl (subVal W) (.id X) (subIncl t) rfl z

def Records (u : subH ℂ V i) (α : Form X) (β : Form V) : Prop :=
  (relRestrictSmooth ℂ (subVal V) (fun _ => regAt_subtype_val)).H i u =
    relIntegralClass (subVal V) (fun _ => regAt_subtype_val) i α β

theorem Records.shrink {u : subH ℂ V i} {β : Form V} (h : Records u α β)
    (ca : d α = 0) (cb : pullGlobal (subVal V) (fun _ => regAt_subtype_val) α = d β) (s : W ⊆ V) :
    Records (sidePull s i u) α
      (pullGlobal (subIncl s) (fun _ => regAt_subtype.mpr regAt_subtype_val) β) := by
  have e := pull_relative_integral (u := subVal W)
    (fun _ => regAt_subtype_val) (f := ContinuousMap.id X) (fun _ => regAt_id)
    (g := subIncl s) (fun _ => regAt_subtype.mpr regAt_subtype_val) rfl ca cb h
  have a : pullGlobal (ContinuousMap.id X) (fun _ => regAt_id) α = α := Form.pull_id _
  rw [a] at e
  exact e

def OpenMatch (x : subH ℂ B i) (α : Form X) : Prop :=
  d α = 0 ∧ ∃ (V : Set X) (_ : IsOpen V) (s : B ⊆ V) (u : subH ℂ V i),
    sidePull s i u = x ∧ (∀ y ∈ V, α.ZeroAt y) ∧ Records u α 0

variable {x : subH ℂ B i}

theorem OpenMatch.support [CompactSpace X] (h : OpenMatch x α) :
    ∃ k : Set X, IsCompact k ∧ Disjoint k B ∧ α.SupportedIn k := by
  obtain ⟨_,V,op,s,_,_,a,_⟩ := h
  exact ⟨Vᶜ,op.isClosed_compl.isCompact,disjoint_left.mpr (fun _ h k => h (s k)),
    fun _ h => a _ (not_not.mp h)⟩

theorem OpenMatch.within (h : OpenMatch x α) (op : IsOpen W) (le : B ⊆ W) :
    ∃ (V : Set X) (_ : IsOpen V) (s : B ⊆ V) (_ : V ⊆ W) (u : subH ℂ V i),
      sidePull s i u = x ∧ Records u α 0 := by
  obtain ⟨c,V,o,s,u,e,z,r⟩ := h
  have b : pullGlobal (subVal V) (fun _ => regAt_subtype_val) α = d (0 : Form V) := by
    rw [map_zero]
    exact ext_of_eqAt fun v _ => pull_global_zero (f := subVal V) (fun _ => regAt_subtype_val)
      (y := v) (z _ v.property)
  have g := Records.shrink r c b (show V ∩ W ⊆ V from inter_subset_left)
  rw [map_zero] at g
  exact ⟨V ∩ W,o.inter op,subset_inter s le,inter_subset_right,_,(sidePull_trans (subset_inter s le) inter_subset_left u).trans e,g⟩

#print axioms OpenMatch.within
end AbsoluteHodge.Bridge.Disk.Shore.Compact
