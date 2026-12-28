module
public import Bridge.K1RouteFast

/-! Keep one compact set of scenes and a common positive margin for
all choices close to the limiting base point. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.K1
open OAI.NumberTheory.Transcendence PeriodBounds HodgeBounds
open Set Metric Filter Topology

lemma shrink_actor {T : Type} [TopologicalSpace T] [T2Space T] {t : T} {S : Set T}
    (hs : S ∈ 𝓝 t) (compact : IsCompact S) {U : Set T} (h : U ∈ 𝓝 t) :
    ∃ A ∈ 𝓝 t, IsCompact A ∧ A ⊆ U := by
  let : CompactSpace S := isCompact_iff_compactSpace.mp compact
  let x : S := ⟨t,mem_of_mem_nhds hs⟩
  have hu : Subtype.val ⁻¹' U ∈ 𝓝 x := continuous_subtype_val.continuousAt h
  obtain ⟨A,ha,closed,sub⟩ := exists_mem_nhds_isClosed_subset hu
  refine ⟨Subtype.val '' A,?_,closed.isCompact.image continuous_subtype_val,image_subset_iff.mpr sub⟩
  have q : Subtype.val '' A ∈ map (Subtype.val : S → T) (𝓝 x) :=
    mem_map.mpr (mem_of_superset ha (subset_preimage_image _ _))
  rw [map_nhds_subtype_val, nhdsWithin_eq_nhds.mpr hs] at q
  exact q

variable [Digit] {V : Chapel} [T2Space V.T]

def simple_scene (V : Chapel) (w : TiltedLaw.wind) (c : ℂ) (t : V.T) : Scene V :=
  (t,w,fun _ => c)

lemma near_performance (O : Origin V) {t : V.T} {S : Set V.T} (hs : S ∈ 𝓝 t)
    (compact : IsCompact S) (w : TiltedLaw.wind) (c : ℂ)
    (hx : ∀ j, (t,c) ∈ (V.f j).P.dom) :
    ∃ (L : TestFamily O) (mark : ∀ j, Scene V → (V.f j).P.Y)
      (δ : ℝ) (A : Set V.T), L.Minted ∧ 0 < δ ∧ A ∈ 𝓝 t ∧ IsCompact A ∧
      ∀ b ∈ A, L.Clear (simple_scene V w c b) δ ∧ ∀ j,
        ∀ᶠ z in 𝓝 (simple_scene V w c b), ContinuousAt (mark j) z ∧ L.Fast δ z j (mark j z) := by
  let f := simple_scene V w c
  have cf : Continuous f := continuous_id.prodMk continuous_const
  obtain ⟨L,y,hy⟩ := start_family O (f t) hx
  choose mark hm using fun j => quick_mark j (hy.2.1 j)
  have positive : ∀ᶠ δ in 𝓝[>] (0:ℝ), 0 < δ := self_mem_nhdsWithin
  obtain ⟨δ,hδ,r,h⟩ := (positive.and
    ((clear_slack hy).and (eventually_all.mpr hm))).exists
  have run := (cf.tendsto t).eventually (r.and
    (eventually_all.mpr fun j => (h j).eventually_nhds))
  obtain ⟨A,hA,comp,sub⟩ := shrink_actor hs compact run
  exact ⟨L,mark,δ,A,hy.1,hδ,hA,comp,fun _ hb => sub hb⟩

end AbsoluteHodge.Bridge.K1

