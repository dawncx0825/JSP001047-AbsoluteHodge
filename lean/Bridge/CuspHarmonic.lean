module
public import OAI.NumberTheory.Transcendence.Geo.Kahler.GlobalHodge
public import OAI.NumberTheory.Transcendence.Geo.Analytic.FormFil

/-! Harmonic projection contracts errors without a closedness assumption. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.Disk.Shore
open OAI.NumberTheory.Transcendence.Analytic Kahler Form
open scoped ComplexOrder
set_option maxHeartbeats 1600000
variable {X : Type*} [TopologicalSpace X] [Plots X] [CManifold X] [CompactSpace X] [T2Space X]
    (τ : KForm X) {p i : ℤ} {α : Form X}

theorem project_filtered (h : IsFil α p) : IsFil (τ.P α) p := by
  refine isFil_iff_hproj.mpr fun j hj => ?_
  rw [←τ.P_hproj,h.hproj_eq_zero hj,map_zero]

include τ in
theorem exact_filtered (h : IsFil α p) (hi : α.HasDeg i)
    (he : ∃ β, d β = α) :
    ∃ β, β.HasDeg (i-1) ∧ IsFil β p ∧ d β = α := by
  obtain ⟨γ,rfl⟩ := he
  refine ⟨τ.K (d γ),τ.K_deg hi,isFil_iff_hproj.mpr fun j hj => ?_,?_⟩
  · rw [←τ.K_hproj,h.hproj_eq_zero hj,map_zero]
  · rw [τ.d_K_closed (by simp),τ.P_d,sub_zero]

private theorem harmonic_orthogonal (α : Form X) :
    τ.metric (τ.P α) (α - τ.P α) = 0 := by
  obtain ⟨d₀,δ₀⟩ := τ.lap_zero.mp (τ.mem_harmonic.mp (τ.P_mem α))
  rw [τ.sub_P,map_add,←τ.metric_δ,←τ.metric_d (τ.P α),d₀,δ₀,map_zero,LinearMap.zero_apply,zero_add,LinearMap.zero_apply]

theorem project_contraction (α : Form X) :
    τ.metric (τ.P α) (τ.P α) ≤ τ.metric α α := by
  have split_energy : τ.metric α α = τ.metric (τ.P α) (τ.P α) +
      τ.metric (α - τ.P α) (α - τ.P α) := by
    have e := harmonic_orthogonal τ α
    have s : τ.metric (α - τ.P α) (τ.P α) = 0 := by
      rw [←τ.metric_conj,e,map_zero]
    calc
      _ = τ.metric (τ.P α + (α - τ.P α)) (τ.P α + (α - τ.P α)) := by
        rw [show τ.P α + (α - τ.P α) = α by abel]
      _ = _ := by simp only [map_add,LinearMap.add_apply,e,s,zero_add,add_zero]
  rw [split_energy]
  exact le_add_of_nonneg_right (τ.metric_nonneg _)

theorem project_error (α β : Form X) :
    (τ.metric (τ.P α - τ.P β) (τ.P α - τ.P β)).re ≤ (τ.metric (α - β) (α - β)).re := by
  rw [←map_sub]
  exact (project_contraction τ (α - β)).1

#print axioms project_filtered
#print axioms exact_filtered
#print axioms project_contraction
#print axioms project_error
end AbsoluteHodge.Bridge.Disk.Shore
