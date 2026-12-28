module
public import Bridge.SeedBoundary

/-! A continuous function that is asymptotically constant on the selected
components cannot isolate the initial marked point. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge
open Filter OAI.NumberTheory.Transcendence
open PeriodBounds.ReturnBounds PeriodBounds.MarkedSystems
open scoped Topology
variable {W : Hall} {σ ι : Type} [Fintype σ] [Fintype ι] {g : ι → W.A}
    {idx : σ → ι} {c : ℕ → Couple W g idx} {k : Stage} {γ α : ℝ}

theorem trail_limit (h : Trail c k γ α) :
    Tendsto (fun n => (c n).pass.lift ((c n).link.fine.mark (c n).link.fine.center))
      atTop (𝓝 W.zero) := by
  intro U hu
  exact (h.closing U hu).mono fun n hn =>
    hn.fine (Metric.mem_ball_self (c n).link.fine.pos)

def FlatAlong (c : ℕ → Couple W g idx) (d : W.Mark → ℝ) : Prop :=
  ∀ᶠ n in atTop, ∀ u v, d ((c n).pass.lift u) = d ((c n).pass.lift v)

theorem trail_accumulates (h : Trail c k γ α) (j : σ)
    (hx : Transcendental ℚ (W.a (g (idx j)))) {d : W.Mark → ℝ}
    (flat : FlatAlong c d) {U : Set W.Mark} (hu : U ∈ 𝓝 W.zero)
    (hd : ContinuousOn d U) :
    ∃ y ∈ U, y ≠ W.zero ∧ d y = d W.zero := by
  have := mark_hausdorff W
  have := mark_compact W
  obtain ⟨K,⟨hn,hk⟩,hku⟩ := (compact_basis_nhds W.zero).mem_iff.mp hu
  have hi := mem_interior_iff_mem_nhds.mpr hn
  have hkf : frontier K ⊆ K := frontier_subset_closure.trans_eq hk.isClosed.closure_eq
  have hf := hk.of_isClosed_subset isClosed_frontier hkf
  have hc := (hd.mono (hkf.trans hku))
  have lim := (hd.continuousAt hu).tendsto.comp (trail_limit h)
  have hlim : d W.zero ∈ d '' frontier K := by
    apply (hf.image_of_continuousOn hc).isClosed.mem_of_tendsto lim
    filter_upwards [trail_boundary h j hx hk hi,flat] with n ht hn'
    obtain ⟨t,ht⟩ := ht
    exact ⟨_,ht,hn' t _⟩
  obtain ⟨y,hy,he⟩ := hlim
  refine ⟨y,hku (hkf hy),?_,he⟩
  rintro rfl
  exact hy.2 hi

theorem isolated_algebraic (hg : Generates W g) (i : ι)
    {U : Set W.Mark} (hu : U ∈ 𝓝 W.zero)
    (rigid : ∀ (m : ℕ) (idx : Fin (m+1) → ι), idx 0 = i →
      ∀ (c : ℕ → Couple W g idx) (k : Stage) (γ α : ℝ), Trail c k γ α →
        ∃ d : W.Mark → ℝ, ContinuousOn d U ∧ FlatAlong c d ∧
          ∀ y ∈ U, d y = d W.zero → y = W.zero) :
    IsAlgebraic ℚ (W.a (g i)) := by
  by_contra hx
  obtain ⟨m,idx,hi,c,k,γ,α,h⟩ := trails hg i hx
  obtain ⟨d,hd,hf,he⟩ := rigid m idx hi c k γ α h
  obtain ⟨y,hy,hne,hy'⟩ := trail_accumulates h 0 (by rwa [hi]) hf hu hd
  exact hne (he y hy hy')

end AbsoluteHodge.Bridge

