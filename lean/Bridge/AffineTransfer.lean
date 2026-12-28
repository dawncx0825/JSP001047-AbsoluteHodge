module
public import Bridge.AffinePath

/-! Pull an isolated path condition to the universal cover of a marked slice. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.Disk
open OAI.NumberTheory.Transcendence PeriodBounds.MarkedSystems
open OAI.NumberTheory.BirchSwinnertonDyer BSD Common Plate Sing Filter Topology
open scoped Common.Analytic TensorProduct
set_option maxHeartbeats 225000
variable {n : ℕ} {f : Parameters n} {Z : QP (Localization.Away f)} (h : Z.Proj)


variable {W : Hall} (ρ : Localization.Away f →+* W.A) {J : Finset (Fin n)}

def projected {R : Type} [CommRing R] (u : R →+* W.A) : C(W.Mark, R →+* ℂ) :=
  ⟨fun y => (markEval W y).comp u, continuous_ringHom_iff.mpr
    (fun r => (continuous_ringHom_iff.mp (markEval W).continuous) (u r))⟩

theorem projected_zero {s : Localization.Away f →+* ℂ} (e : Selected f s J W ρ) :
    projected (W := W) ρ W.zero = s := by
  change (W.loc W.zero).toRingHom.comp ρ = s
  rw [W.loc_zero]
  exact e.1

set_option backward.isDefEq.respectTransparency false in
theorem isolated_selected (e : Selected f (projected (W := W) ρ W.zero) J W ρ)
    (p : ℕ) (v : (Z.B (projected (W := W) ρ W.zero) ℚ).slice (2*(p:ℤ)))
    (hr : ringRigid h (projected (W := W) ρ W.zero) J p v) :
    isolatedQ (W := W) (h.bc ρ) (p := p) v := by
  obtain ⟨U,hU,hu⟩ := hr
  obtain ⟨V,hV,hz,hin⟩ := W.covering.isLocalHomeomorph.isLocallyInjective W.zero
  obtain ⟨S,⟨hS,hc⟩,hs⟩ := (LocallyPathConnectedSpace.path_connected_basis W.zero).mem_iff.mp
    (inter_mem ((projected (W := W) ρ).continuous.continuousAt hU) (hV.mem_nhds hz))
  filter_upwards [hS] with y hy
  intro hf
  obtain ⟨δ,hδ⟩ := hc.joinedIn W.zero (mem_of_mem_nhds hS) y hy
  apply hin (hs hy).2 hz
  apply e.2.2
  apply hu (projected (W := W) ρ y) (δ.map (projected (W := W) ρ).continuous) (fun u => (hs (hδ u)).1) (e.2.1 (W.loc y))
  unfold markQ at hf
  rw [Subsingleton.elim (PathQ.some W.zero y) (PathQ.mk δ)] at hf
  exact hf

end AbsoluteHodge.Bridge.Disk

