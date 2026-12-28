module
public import Bridge.Embedding

/-! Simultaneously control all embeddings and all classes in the same degree.
The extension is chosen after the variety and degree but before the embedding. -/
public section
namespace AbsoluteHodge.Bridge
open OAI.NumberTheory.BirchSwinnertonDyer
open BSD Plate ExtQ Rzn Module Filter Sing AbsoluteHodge.Polar
open scoped Topology

variable {K : Type} [Field K] [Algebra ℚ K] [FiniteDimensional ℚ K]
    (X : QP K) (p : ℕ)

theorem simultaneous_of_local
    (loc : ∀ (b : K →+* Qbar) v, emb ℂ v ∈ (weightZero X b p).F 0 →
      ∀ᶠ g in 𝓝 1, (weightZero X b p).rhoC g (emb ℂ v) = emb ℂ v) :
    ∃ L : FiniteGaloisIntermediateField ℚ Qbar, ∀ (i : K →ₐ[ℚ] ℂ),
      (point i).fieldRange ≤ L.toIntermediateField ∧
      ∀ g ∈ L.toIntermediateField.fixingSubgroup,
        let b := (point i).toRingHom
        ∀ v : (Betti (X.pt (arch b)) ℚ).slice (2*(p:ℤ)),
          emb ℂ v ∈ (X.realizeN b (2*(p:ℤ))).F p →
          cycl₂ g ^ (p : ℤ) • (X.gact b ℚ_[2] g).slice (2*(p:ℤ))
            (inflateN (X.pt (arch b)) ℚ_[2] (2*(p:ℤ)) (emb ℚ_[2] v)) =
            inflateN (X.pt (arch b)) ℚ_[2] (2*(p:ℤ)) (emb ℚ_[2] v) := by
  have h : ∀ᶠ g in 𝓝 (1 : GalAbs ℚ), ∀ (i : K →ₐ[ℚ] ℂ),
      g ∈ (point i).fieldRange.fixingSubgroup ∧
      ∀ v, emb ℂ v ∈ (weightZero X (point i).toRingHom p).F 0 →
        (weightZero X (point i).toRingHom p).ρ g (emb ℚ_[2] v) = emb ℚ_[2] v := by
    apply eventually_all.mpr
    intro i
    have : FiniteDimensional ℚ (point i).fieldRange :=
      Module.Finite.of_surjective (point i).rangeRestrict.toLinearMap
        (point i).rangeRestrict_surjective
    exact Eventually.and
      ((point i).fieldRange.fixingSubgroup_isOpen.mem_nhds (Subgroup.one_mem _))
      (uniform_fixed _ (loc _))
  obtain ⟨L, hL⟩ := (InfiniteGalois.krullTopology_mem_nhds_one_iff_of_isGalois _).mp h
  refine ⟨L, fun i => ⟨?_, ?_⟩⟩
  · intro x hx
    rw [← InfiniteGalois.fixedField_fixingSubgroup L.toIntermediateField,
      IntermediateField.mem_fixedField_iff]
    exact fun g hg => ((point i).fieldRange.mem_fixingSubgroup_iff g).mp (hL hg i).1 x hx
  · intro g hg b v hv
    have e := congrArg (inflateN (X.pt (arch b)) ℚ_[2] (2*(p:ℤ)))
      ((hL hg i).2 v (hodge_weightZero X b p hv))
    simpa only [b, weightZero, twist_ρ, LinearMap.smul_apply, map_smul, X.inflateN_realizeN_ρ] using e

end AbsoluteHodge.Bridge
