module

public import Mathlib.Analysis.Complex.Polynomial.Basic
public import OAI.NumberTheory.Transcendence.Fields.Automorphism

/-!
# Rationality of finite orbit averages

A complex automorphism may permute individual vectors. Reindexing the
whole finite family fixes its average, which therefore descends to ℚ.
-/

public section

namespace AbsoluteHodge

open OAI.NumberTheory.Transcendence

variable {ι : Type*}

/-- The fixed field of the full abstract automorphism group of ℂ over ℚ. -/
theorem complex_fixed_iff (z : ℂ) :
    (∀ σ : ℂ ≃ₐ[ℚ] ℂ, σ z = z) ↔ ∃ q : ℚ, algebraMap ℚ ℂ q = z :=
  Fields.fixed_iff ℚ z

/-- Reindex the sum of vectors, not the set of their coordinate values.
Distinct vectors can agree at one coordinate. -/
theorem orbitMean_fixed (s : Finset (ι → ℂ))
    (hs : ∀ σ : ℂ ≃ₐ[ℚ] ℂ, ∀ v ∈ s, σ ∘ v ∈ s) (i : ι) (σ : ℂ ≃ₐ[ℚ] ℂ) :
    σ ((∑ v ∈ s, v i) / (s.card : ℂ)) = (∑ v ∈ s, v i) / (s.card : ℂ) := by
  rw [map_div₀, map_natCast, map_sum]
  congr 1
  refine Finset.sum_nbij' (fun v => σ ∘ v) (fun v => σ.symm ∘ v)
    (hs σ) (hs σ.symm) ?_ ?_ (fun _ _ => rfl)
  · intro v _
    exact funext fun j => σ.symm_apply_apply (v j)
  · intro v _
    exact funext fun j => σ.apply_symm_apply (v j)

/-- A finite set stable under every automorphism has a rational mean.
The empty sum gives zero, so no nonemptiness hypothesis is required. -/
theorem orbitMean_rational (s : Finset (ι → ℂ))
    (hs : ∀ σ : ℂ ≃ₐ[ℚ] ℂ, ∀ v ∈ s, σ ∘ v ∈ s) :
    ∃ w : ι → ℚ, ∀ i, algebraMap ℚ ℂ (w i) = (∑ v ∈ s, v i) / (s.card : ℂ) :=
  Classical.axiomOfChoice fun i => (complex_fixed_iff _).mp (orbitMean_fixed s hs i)

/-- Vector version for abstract ring automorphisms of ℂ. -/
theorem orbitMean_vector (s : Finset (ι → ℂ))
    (hs : ∀ σ : ℂ ≃+* ℂ, ∀ v ∈ s, σ ∘ v ∈ s) :
    ∃ w : ι → ℚ, algebraMap ℚ ℂ ∘ w = (s.card : ℂ)⁻¹ • ∑ v ∈ s, v := by
  obtain ⟨w, hw⟩ := orbitMean_rational s (fun σ => hs σ.toRingEquiv)
  refine ⟨w, funext fun i => ?_⟩
  rw [Function.comp_apply, hw, Pi.smul_apply, Finset.sum_apply, smul_eq_mul, div_eq_mul_inv,
    mul_comm]

/-- For an embedded coefficient field (such as ℚ₂), the original mean
already has rational coordinates if the complex image is stable. -/
theorem orbitMean_embedding {K : Type*} [Field K] [CharZero K]
    (f : K →+* ℂ) (s : Finset (ι → K))
    (hs : ∀ σ : ℂ ≃ₐ[ℚ] ℂ, ∀ v ∈ s, ∃ w ∈ s, f ∘ w = σ ∘ f ∘ v) :
    ∃ q : ι → ℚ, algebraMap ℚ K ∘ q = (s.card : K)⁻¹ • ∑ v ∈ s, v := by
  let e : (ι → K) ↪ (ι → ℂ) :=
    ⟨fun v => f ∘ v, fun _ _ h => funext fun i => f.injective (congrFun h i)⟩
  have hst : ∀ σ : ℂ ≃ₐ[ℚ] ℂ, ∀ z ∈ s.map e, σ ∘ z ∈ s.map e := by
    intro σ z hz
    obtain ⟨v, hv, rfl⟩ := Finset.mem_map.mp hz
    obtain ⟨w, hw, hw'⟩ := hs σ v hv
    exact Finset.mem_map.mpr ⟨w, hw, hw'⟩
  obtain ⟨q, hq⟩ := orbitMean_rational (s.map e) hst
  refine ⟨q, funext fun i => f.injective ?_⟩
  rw [Function.comp_apply, ← RingHom.comp_apply,
    Subsingleton.elim (f.comp (algebraMap ℚ K)) (algebraMap ℚ ℂ), hq,
    Finset.card_map, Finset.sum_map, Pi.smul_apply, Finset.sum_apply, smul_eq_mul,
    map_mul, map_inv₀, map_natCast, map_sum, div_eq_mul_inv, mul_comm]
  rfl

end AbsoluteHodge
