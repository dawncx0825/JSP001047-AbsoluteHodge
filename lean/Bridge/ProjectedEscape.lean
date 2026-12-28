module
public import Bridge.SeedDefect

/-! Escape after projection along a pointed map of marked bases. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge
open Filter OAI.NumberTheory.Transcendence
open PeriodBounds.ReturnBounds PeriodBounds.MarkedSystems
open scoped Topology
variable {W : Hall} {σ ι : Type} [Fintype σ] [Fintype ι] {g : ι → W.A}
    {idx : σ → ι} {c : ℕ → Couple W g idx} {k : Stage} {γ α : ℝ}

variable {V : Hall} (F : Pass W V) (hF : F.Pointed)
include hF

theorem projected_boundary (h : Trail c k γ α) (j : σ)
    (hx : Transcendental ℚ (W.a (g (idx j)))) {a : V.A} (ha : g (idx j) = F.ψ a)
    {K : Set V.Mark} (hk : IsCompact K) (hi : V.zero ∈ interior K) :
    ∀ᶠ n in atTop, ∃ t, F.lift ((c n).pass.lift t) ∈ frontier K := by
  have := mark_hausdorff V
  obtain ⟨R,hR⟩ := hk.bddAbove_image (continuous_markCoord (W := V) a).norm.continuousOn
  have hu : F.lift ⁻¹' interior K ∈ 𝓝 W.zero :=
    F.lift.continuous.continuousAt (isOpen_interior.mem_nhds (show F.lift W.zero ∈ interior K by
      rw [hF]; exact hi))
  filter_upwards [h.closing _ hu] with n hn
  obtain ⟨y,hy⟩ := couple_unbounded (c n) j hx R
  have hin := hn.fine (Metric.mem_ball_self (c n).link.fine.pos)
  refine boundary_hit (F.lift.continuous.comp (c n).pass.lift.continuous) hk.isClosed hin
    (b := y) ?_
  intro hb
  apply hy.not_ge
  apply hR
  refine ⟨_,hb,?_⟩
  simp only [Function.comp_apply,markCoord,F.loc_lift,ha,Hom.pt_apply]

theorem projected_accumulates (h : Trail c k γ α) (j : σ)
    (hx : Transcendental ℚ (W.a (g (idx j)))) {a : V.A} (ha : g (idx j) = F.ψ a)
    {d : V.Mark → ℝ}
    (flat : FlatAlong c (d ∘ F.lift)) {U : Set V.Mark} (hu : U ∈ 𝓝 V.zero)
    (hd : ContinuousOn d U) :
    ∃ y ∈ U, y ≠ V.zero ∧ d y = d V.zero := by
  have := mark_hausdorff V
  have := mark_compact V
  obtain ⟨K,⟨hn,hk⟩,hku⟩ := (compact_basis_nhds V.zero).mem_iff.mp hu
  have hi := mem_interior_iff_mem_nhds.mpr hn
  have hkf : frontier K ⊆ K := frontier_subset_closure.trans_eq hk.isClosed.closure_eq
  have hf := hk.of_isClosed_subset isClosed_frontier hkf
  have hc := (hd.mono (hkf.trans hku))
  have hm := F.lift.continuous.continuousAt.tendsto.comp (trail_limit h)
  rw [hF] at hm
  have lim := (hd.continuousAt hu).tendsto.comp hm
  have hlim : d V.zero ∈ d '' frontier K := by
    apply (hf.image_of_continuousOn hc).isClosed.mem_of_tendsto lim
    filter_upwards [projected_boundary F hF h j hx ha hk hi,flat] with n ht hn'
    obtain ⟨t,ht⟩ := ht
    exact ⟨_,ht,hn' t _⟩
  obtain ⟨y,hy,he⟩ := hlim
  refine ⟨y,hku (hkf hy),?_,he⟩
  rintro rfl
  exact hy.2 hi

end AbsoluteHodge.Bridge

