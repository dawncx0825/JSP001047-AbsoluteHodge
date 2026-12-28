module

public import AbsoluteHodge.Trace
public import OAI.NumberTheory.Transcendence.Groups.VecDescent

/-! # Recover a single component without counting embeddings

Use the sum of distinct translates. The original translate is the only
one seen by the chosen restriction map. This also covers the zero vector.
-/

public section
namespace AbsoluteHodge

open Matrix OAI.NumberTheory.Transcendence Groups Arith.Local MumfordTate

variable {n m : Type} [DecidableEq n] [Fintype n] {X : Sys ⊥ n}

/-- The two comparison conclusions for the rational mean. -/
theorem trace_comparison (he : X.Etale) (hc : X.CommonEt) (hb : X.FixedVectorLemma)
    (p : Nat.Primes) (u : n → ℚ) (s : Finset (n → ℚ_[p]))
    (hs : ∀ x, x ∈ s ↔ ∃ γ, (X.rhoAdic p γ).val *ᵥ vecMap (algebraMap ℚ ℚ_[p]) u = x) :
    ∃ q d : n → ℚ,
      vecMap (algebraMap ℚ ℚ_[p]) q = (s.card : ℚ_[p])⁻¹ • ∑ x ∈ s, x ∧
      X.P.val *ᵥ vecMap (algebraMap ℚ ℂ) q = vecMap (algebraMap ℚ ℂ) d ∧
      ∀ (l : Nat.Primes) γ,
        (X.rhoAdic l γ).val *ᵥ vecMap (algebraMap ℚ ℚ_[l]) q = vecMap (algebraMap ℚ ℚ_[l]) q := by
  obtain ⟨q, hq, hf⟩ := common_trace he hc p u s hs
  have hfix (γ) : (X.rho p γ).val *ᵥ vecMap (algebraMap ℚ ℂ) q =
      vecMap (algebraMap ℚ ℂ) q := by
    have h := congrArg (vecMap (stdEmb p)) (hf p γ)
    rw [vecMap_mulVec, vecMap_vecMap,
      Subsingleton.elim ((stdEmb p).comp (algebraMap ℚ ℚ_[p])) (algebraMap ℚ ℂ)] at h
    rw [← he.map_rhoAdic]
    exact h
  obtain ⟨d, hd⟩ := isRationalPoint_vec_iff.mp (hb p _ (isRationalPoint_vecMap q) hfix).1
  exact ⟨q, d, hq, hd.symm, hf⟩

/-- A projection that kills every other distinct translate reads the original
component off a rational class with rational de Rham image, fixed at all primes. -/
theorem recover_component (he : X.Etale) (hc : X.CommonEt) (hb : X.FixedVectorLemma)
    (p : Nat.Primes) (u : n → ℚ) (R : Matrix m n ℚ)
    (hfin : (Set.range fun γ =>
       (X.rhoAdic p γ).val *ᵥ vecMap (algebraMap ℚ ℚ_[p]) u).Finite)
    (hsupp : ∀ γ, (X.rhoAdic p γ).val *ᵥ vecMap (algebraMap ℚ ℚ_[p]) u ≠
        vecMap (algebraMap ℚ ℚ_[p]) u →
      R.map (algebraMap ℚ ℚ_[p]) *ᵥ
        ((X.rhoAdic p γ).val *ᵥ vecMap (algebraMap ℚ ℚ_[p]) u) = 0) :
    ∃ w d : n → ℚ, R *ᵥ w = R *ᵥ u ∧
      X.P.val *ᵥ vecMap (algebraMap ℚ ℂ) w = vecMap (algebraMap ℚ ℂ) d ∧
      ∀ (l : Nat.Primes) γ,
        (X.rhoAdic l γ).val *ᵥ vecMap (algebraMap ℚ ℚ_[l]) w = vecMap (algebraMap ℚ ℚ_[l]) w := by
  let s := hfin.toFinset
  have hu : vecMap (algebraMap ℚ ℚ_[p]) u ∈ s := by
    apply hfin.mem_toFinset.mpr
    exact ⟨1, by simp only [he.rhoAdic_one, Units.val_one, one_mulVec]⟩
  have hn : (s.card : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr (Finset.card_ne_zero.mpr ⟨_, hu⟩)
  obtain ⟨q,d,hq,hd,hf⟩ := trace_comparison he hc hb p u s (fun _ => hfin.mem_toFinset)
  refine ⟨(s.card : ℚ) • q, (s.card : ℚ) • d, ?_, ?_, ?_⟩
  · apply vecMap_injective (algebraMap ℚ ℚ_[p])
    rw [vecMap_mulVec, vecMap_mulVec, map_smulₛₗ, map_natCast, hq,
        smul_inv_smul₀ hn, mulVec_sum]
    apply Finset.sum_eq_single_of_mem _ hu
    intro x hx hne
    obtain ⟨γ, rfl⟩ := hfin.mem_toFinset.mp hx
    exact hsupp γ hne
  · rw [map_smulₛₗ, map_smulₛₗ, mulVec_smul, hd]
  · intro l γ
    rw [map_smulₛₗ, mulVec_smul, hf]

end AbsoluteHodge
