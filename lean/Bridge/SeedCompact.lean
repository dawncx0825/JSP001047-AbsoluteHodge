module
public import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.MarkedSpreads
import OAI.NumberTheory.Transcendence.Geo.An.SolDense
import OAI.NumberTheory.Transcendence.Geo.An.Smooth
import OAI.NumberTheory.Transcendence.Curves.Paths.Covering

/-! Compact neighborhoods on universal covers of smooth affine bases. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge
open Filter AlgebraicGeometry OAI.NumberTheory.Transcendence PeriodBounds.MarkedSystems
open scoped Topology

theorem chart_compact {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    [LocallyCompactSpace Y] (e : OpenPartialHomeomorph X Y) (x : X) (hx : x ∈ e.source)
    (s : Set X) (hs : s ∈ 𝓝 x) : ∃ K ∈ 𝓝 x, K ⊆ s ∧ IsCompact K := by
  have hy := e.map_source hx
  have ht : e.symm ⁻¹' s ∈ 𝓝 (e x) :=
    e.symm.continuousAt hy (show s ∈ 𝓝 (e.symm (e x)) by rwa [e.left_inv hx])
  obtain ⟨U,⟨hu,hc⟩,hle⟩ := (compact_basis_nhds (e x)).mem_iff.mp
    (inter_mem ht (e.open_target.mem_nhds hy))
  refine ⟨e.symm '' U,?_,Set.image_subset_iff.mpr (fun _ h => (hle h).1),
    hc.image_of_continuousOn (e.continuousOn_symm.mono (fun _ h => (hle h).2))⟩
  filter_upwards [e.continuousAt hx hu,e.open_source.mem_nhds hx] with z hz hz'
  exact ⟨e z,hz,e.left_inv hz'⟩

theorem mark_hausdorff (W : Hall) : T2Space W.Mark := Curves.Covering.t2Space W.covering

theorem point_compact (W : Hall) : LocallyCompactSpace W.Pt where
  local_compact_nhds x s hs := by
    have : Smooth (Sp.map (algebraMap W.E W.A)) :=
      HasRingHomProperty.Spec_iff.mpr (RingHom.smooth_algebraMap.mpr inferInstance)
    let e := (Sol.ptHomeo (algebraMap W.E ℂ) W.A).toOpenPartialHomeomorph
    obtain ⟨n,f,hf⟩ := Analytic.CManifold.exists_dim (e x)
    exact chart_compact (e.trans f.toOpenPartialHomeomorph) x ⟨Set.mem_univ _,hf⟩ s hs

theorem mark_compact (W : Hall) : LocallyCompactSpace W.Mark where
  local_compact_nhds x s hs := by
    have := point_compact W
    obtain ⟨e,hx,_⟩ := W.covering.isLocalHomeomorph x
    exact chart_compact e x hx s hs

end AbsoluteHodge.Bridge

