module
public import Geometry.Analytic

/-! A fixed value cannot travel out of a compact neighborhood of an
isolated fiber. Paths are stopped at the first crossing. -/

public section
namespace AbsoluteHodge.Analytic
open Set Filter Topology Metric

variable {E : Type} [MetricSpace E] {x : E} {r : ℝ}

theorem first_exit {p : ℝ → E} (hp : Continuous p)
    (h0 : dist (p 0) x < r) (h1 : r < dist (p 1) x) :
    ∃ t ∈ Icc (0 : ℝ) 1, dist (p t) x = r ∧
      ∀ s ∈ Icc (0 : ℝ) t, p s ∈ closedBall x r := by
  let d := fun s => dist (p s) x
  have hd : Continuous d := hp.dist continuous_const
  have hb : IsCompact (Icc (0 : ℝ) 1 ∩ {s | r ≤ d s}) :=
    isCompact_Icc.inter_right (isClosed_le continuous_const hd)
  obtain ⟨t,⟨ht,htr⟩,hl⟩ := hb.exists_isLeast ⟨1,⟨zero_le_one,le_rfl⟩,le_of_lt h1⟩
  obtain ⟨u,hu,he⟩ := intermediate_value_Icc ht.1 hd.continuousOn
    (show r ∈ Icc (d 0) (d t) from ⟨h0.le,htr⟩)
  have hut : u = t :=
    le_antisymm hu.2 (hl ⟨⟨hu.1,hu.2.trans ht.2⟩,he.ge⟩)
  subst u
  refine ⟨t,ht,he,fun s hs => mem_closedBall.mpr ?_⟩
  rcases hs.2.eq_or_lt with e|l
  · exact e.symm ▸ he.le
  · exact le_of_not_gt fun h => l.not_ge (hl ⟨⟨hs.1,hs.2.trans ht.2⟩,le_of_lt h⟩)

variable [ProperSpace E] {V : Type} [TopologicalSpace V] [T2Space V]

theorem boundary_exclusion {C : Set E} (hc : IsClosed C) {g : E → V}
    (hg : ∀ᶠ y in 𝓝 x, ContinuousAt g y)
    (hi : ∀ᶠ y in 𝓝 x, y ∈ C ∩ {z | g z = g x} → y = x) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ᶠ y in 𝓝 x, ∀ z ∈ C ∩ sphere x r, g z ≠ g y := by
  obtain ⟨R,hR,h⟩ := nhds_basis_closedBall.mem_iff.mp (hg.and hi)
  filter_upwards [Ioc_mem_nhdsGT hR] with r hr
  let S := C ∩ sphere x r
  have hs : IsCompact S := (isCompact_sphere x r).inter_left hc
  have incl : S ⊆ closedBall x R :=
    fun _ hz => mem_closedBall.mpr ((mem_sphere.mp hz.2).trans_le hr.2)
  have hcl := (hs.image_of_continuousOn
    (show ContinuousOn g S from fun z hz => (h (incl hz)).1.continuousWithinAt)).isClosed
  have hn : g x ∉ g '' S := by
    rintro ⟨z,hz,he⟩
    have hz' := (h (incl hz)).2 ⟨hz.1,he⟩
    exact hr.1.ne (by simpa [hz'] using mem_sphere.mp hz.2)
  filter_upwards [hg.self_of_nhds.eventually (hcl.isOpen_compl.eventually_mem hn)] with y hy
  exact fun z hz he => hy ⟨z,hz,he⟩

end AbsoluteHodge.Analytic
