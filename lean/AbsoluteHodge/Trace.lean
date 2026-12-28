module

public import AbsoluteHodge.Descent
public import AbsoluteHodge.Fixed
public import AbsoluteHodge.Closed
public import OAI.NumberTheory.Transcendence.MumfordTate.G.BaseDefs
public import OAI.NumberTheory.Transcendence.Groups.VecSpan
public import OAI.NumberTheory.Transcendence.Groups.Affine.Twist

/-! # The normalized orbit sum in a realization system -/

public section

namespace AbsoluteHodge

open Matrix OAI.NumberTheory.Transcendence
open Groups Arith.Local MumfordTate

variable {n : Type} [DecidableEq n] [Fintype n]

/-- The orbit itself is stable under every member of the common group
and under every field automorphism, even if individual points are not rational. -/
theorem orbit_stable {S H : Subgroup (GL n ℂ)}
    (hc : zSubgroupClosure (S : Set (GL n ℂ)) = H)
    (hd : DefinedOver ℚ (H : Set (GL n ℂ))) (u : n → ℚ)
    {s : Finset (n → ℂ)}
    (hs : ∀ x, x ∈ s ↔ ∃ g ∈ S, g.val *ᵥ vecMap (algebraMap ℚ ℂ) u = x) :
    (∀ g ∈ H, ∀ x ∈ s, g.val *ᵥ x ∈ s) ∧ (∀ σ : GalC, ∀ x ∈ s, σ ∘ x ∈ s) := by
  have hin : S ≤ H := hc ▸ subset_zSubgroupClosure (S : Set (GL n ℂ))
  have orbit (g : GL n ℂ) (hg : g ∈ H) : g.val *ᵥ vecMap (algebraMap ℚ ℂ) u ∈ s := by
    rw [← hc] at hg
    exact mem_finite_orbit_closure (fun a ha => (hs _).mpr ⟨a, ha, rfl⟩) ⟨S, rfl⟩ hg
  constructor
  · intro g hg x hx
    obtain ⟨a, ha, rfl⟩ := (hs x).mp hx
    rw [mulVec_mulVec]
    exact orbit (g*a) (H.mul_mem hg (hin ha))
  · intro σ x hx
    obtain ⟨a, ha, rfl⟩ := (hs x).mp hx
    change vecMap σ.toRingHom (a.val *ᵥ vecMap (algebraMap ℚ ℂ) u) ∈ s
    rw [vecMap_mulVec, vecMap_vecMap,
      Subsingleton.elim (σ.toRingHom.comp (algebraMap ℚ ℂ)) (algebraMap ℚ ℂ)]
    exact orbit (twist σ a) (hd σ (Fixes.rat σ) (hin ha))

variable {K : IntermediateField ℚ ℂ} {X : Sys K n}

/-- The same rational vector gives the normalized p-adic orbit sum and
is invariant at every prime. No choice of a compatible family of embeddings
of the different completions is required. -/
theorem common_trace (he : X.Etale) (hc : X.CommonEt)
    (p : Nat.Primes) (u : n → ℚ) (s : Finset (n → ℚ_[p]))
    (hs : ∀ x, x ∈ s ↔ ∃ γ, (X.rhoAdic p γ).val *ᵥ vecMap (algebraMap ℚ ℚ_[p]) u = x) :
    ∃ q : n → ℚ,
      vecMap (algebraMap ℚ ℚ_[p]) q = (s.card : ℚ_[p])⁻¹ • ∑ x ∈ s, x ∧
      ∀ (l : Nat.Primes) γ,
        (X.rhoAdic l γ).val *ᵥ vecMap (algebraMap ℚ ℚ_[l]) q = vecMap (algebraMap ℚ ℚ_[l]) q := by
  obtain ⟨H, hd, hc⟩ := hc
  let e : (n → ℚ_[p]) ↪ (n → ℂ) := ⟨vecMap (stdEmb p), vecMap_injective _⟩
  have transport (γ) :
      e ((X.rhoAdic p γ).val *ᵥ vecMap (algebraMap ℚ ℚ_[p]) u) =
        (X.rho p γ).val *ᵥ vecMap (algebraMap ℚ ℂ) u := by
    change vecMap (stdEmb p) _ = _
    rw [vecMap_mulVec, vecMap_vecMap, ← he.map_rhoAdic,
      Subsingleton.elim ((stdEmb p).comp (algebraMap ℚ ℚ_[p])) (algebraMap ℚ ℂ)]
    rfl
  have hmem (x) : x ∈ s.map e ↔ ∃ g ∈ (he.rhoHom p).range,
      g.val *ᵥ vecMap (algebraMap ℚ ℂ) u = x := by
    constructor
    · intro hx
      obtain ⟨v, hv, rfl⟩ := Finset.mem_map.mp hx
      obtain ⟨γ, rfl⟩ := (hs _).mp hv
      exact ⟨_, ⟨γ, rfl⟩, (transport γ).symm⟩
    · rintro ⟨g, ⟨γ, rfl⟩, rfl⟩
      exact Finset.mem_map.mpr ⟨_, (hs _).mpr ⟨γ, rfl⟩, transport γ⟩
  obtain ⟨hstable, hgal⟩ := orbit_stable (S := (he.rhoHom p).range) (hc p) hd u hmem
  obtain ⟨q,hq⟩ := orbitMean_vector (s.map e) hgal
  have hm : vecMap (algebraMap ℚ ℂ) q =
      vecMap (stdEmb p) ((s.card : ℚ_[p])⁻¹ • ∑ x ∈ s, x) := by
    change algebraMap ℚ ℂ ∘ q = _
    rw [hq, Finset.card_map, Finset.sum_map, map_smulₛₗ, map_inv₀, map_natCast, map_sum]
    rfl
  refine ⟨q, ?_, ?_⟩
  · apply vecMap_injective (stdEmb p)
    rw [vecMap_vecMap, Subsingleton.elim ((stdEmb p).comp (algebraMap ℚ ℚ_[p])) (algebraMap ℚ ℂ)]
    exact hm
  · intro l γ
    have hg := X.rho_mem_etGroup l γ
    rw [hc] at hg
    have hf := fixed_mean hstable hg
    rw [← hq] at hf
    apply vecMap_injective (stdEmb l)
    rw [vecMap_mulVec, vecMap_vecMap, Subsingleton.elim ((stdEmb l).comp
      (algebraMap ℚ ℚ_[l])) (algebraMap ℚ ℂ)]
    rw [← he.map_rhoAdic] at hf
    exact hf

end AbsoluteHodge
