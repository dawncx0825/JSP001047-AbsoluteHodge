module
public import Bridge.SeedEscape
public import Bridge.SeedCompact

/-! Escaping components meet the boundary of every compact isolating neighborhood. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge
open Filter OAI.NumberTheory.Transcendence
open PeriodBounds.ReturnBounds PeriodBounds.MarkedSystems
open scoped Topology
variable {W : Hall} {σ ι : Type} [Fintype σ] [Fintype ι] {g : ι → W.A}
    {idx : σ → ι} {c : ℕ → Couple W g idx} {k : Stage} {γ α : ℝ}

theorem boundary_hit {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    [PreconnectedSpace X] {f : X → Y} (hf : Continuous f) {K : Set Y}
    (hk : IsClosed K) {a b : X} (ha : f a ∈ interior K) (hb : f b ∉ K) :
    ∃ t, f t ∈ frontier K := by
  by_contra! h
  have hc : Set.univ ⊆ f ⁻¹' interior K ∪ f ⁻¹' Kᶜ := by
    intro x _
    by_cases hx : f x ∈ K
    · exact Or.inl (by
        change f x ∈ interior K
        by_contra hn
        exact h x ⟨subset_closure hx,hn⟩)
    exact Or.inr hx
  obtain ⟨t,_,hi,ho⟩ := isPreconnected_univ _ _
    (isOpen_interior.preimage hf) (hk.isOpen_compl.preimage hf) hc
    ⟨a,Set.mem_univ _,ha⟩ ⟨b,Set.mem_univ _,hb⟩
  exact ho (interior_subset hi)

theorem trail_boundary (h : Trail c k γ α) (j : σ)
    (hx : Transcendental ℚ (W.a (g (idx j))))
    {K : Set W.Mark} (hk : IsCompact K) (hi : W.zero ∈ interior K) :
    ∀ᶠ n in atTop, ∃ t, (c n).pass.lift t ∈ frontier K := by
  have := mark_hausdorff W
  obtain ⟨R,hR⟩ := hk.bddAbove_image (continuous_markCoord (W := W) (g (idx j))).norm.continuousOn
  filter_upwards [h.closing _ (isOpen_interior.mem_nhds hi)] with n hn
  obtain ⟨y,hy⟩ := couple_unbounded (c n) j hx R
  have ha := hn.fine (Metric.mem_ball_self (c n).link.fine.pos)
  exact boundary_hit (c n).pass.lift.continuous hk.isClosed ha
    (show (c n).pass.lift y ∉ K from fun hy' => hy.not_ge (hR ⟨_,hy',rfl⟩))

end AbsoluteHodge.Bridge

