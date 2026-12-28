module
public import Bridge.HodgeHolomorphicGerm

/-! Read non-isolation on one local branch. An injective marked point
cannot have a coordinate from the base field on such an affine chart. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.Disk
open OAI.NumberTheory.BirchSwinnertonDyer BSD Common Plate Topology Filter
open scoped BSD.Common.Analytic

theorem nonisolated_chart {D : Type} [TopologicalSpace D] [OpenLC D] {V : D → Type}
    (t : PathSys V) (P : ∀ d, V d → Prop)
    {U : Type} [TopologicalSpace U] [LocallyPathConnectedSpace U]
    (i : U → D) (hi : IsLocalHomeomorph i) (z : U) (s : ∀ w, V (i w))
    (hs : (t.comap hi.continuous).Flat s) :
    Nonisolated t P (i z) (s z) ↔ ∃ᶠ w in 𝓝[≠] z, P (i w) (s w) := by
  let j : U → t.Total := fun w => ⟨i w,s w⟩
  have hj : IsLocalHomeomorph j := IsLocalHomeomorph.of_comp (g := t.proj)
    hi t.isCoveringMap_proj.isLocalHomeomorph (t.continuous_section hs)
  change (∃ᶠ y : t.Total in 𝓝[≠] (j z), P y.base y.val) ↔ _
  rw [frequently_nhdsWithin_iff,frequently_nhdsWithin_iff,← hj.map_nhds_eq z,frequently_map]
  constructor
  · exact fun h => h.mono fun w hw => ⟨hw.1,fun he => hw.2 (congrArg j he)⟩
  · intro h
    obtain ⟨e,hz,he⟩ := hj z
    apply (h.and_eventually (e.open_source.eventually_mem hz)).mono
    rintro w ⟨⟨hw,hne⟩,h'⟩
    exact ⟨hw,fun eq => hne (e.injOn h' hz (by rw [← he]; exact eq))⟩

section
variable {k R : Type} [Field k] [CommRing R] {a : k →+* R} {σ : k →+* ℂ}
    {U : Set ℂ} (hU : IsOpen U) (i : U → (Sch.spec a).pt σ) (z : U)
    {c : R} (hi : ∀ w : U, (i w).val c = w.val)

include hi hU in
theorem coord_not_in_range (hj : Function.Injective (i z).val) :
    z.val ∉ Set.range σ := by
  rintro ⟨x,hx⟩
  have e (w : U) : (i w).val (a x) = σ x := DFunLike.congr_fun (i w).property x
  have ec : c = a x := hj ((hi z).trans (hx.symm.trans (e z).symm))
  apply not_isOpen_singleton (z : ℂ)
  have h : U = {(z : ℂ)} := by
    apply Set.eq_singleton_iff_unique_mem.mpr
    refine ⟨z.property,fun w hw => ?_⟩
    let t : U := ⟨w,hw⟩
    exact (hi t).symm.trans ((congrArg (i t).val ec).trans ((e t).trans hx))
  exact h ▸ hU

include hi hU in
theorem nonisolated_of_isolated_in_range (hj : Function.Injective (i z).val)
    (P : U → Prop) (h : (∀ᶠ w in 𝓝[≠] z, ¬ P w) → z.val ∈ Set.range σ) :
    ∃ᶠ w in 𝓝[≠] z, P w :=
  fun hn => coord_not_in_range hU i z hi hj (h hn)

end
end AbsoluteHodge.Bridge.Disk
