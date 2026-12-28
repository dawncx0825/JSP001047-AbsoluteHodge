module

public import AbsoluteHodge.Trace

/-! # Descent from conjugates to every embedding

The étale coordinates at different embeddings are expressed in a common
basis over the ground field. The statement concerns the comparison matrices.
The existence of geometric base-change identifications is a separate input.
-/
public section

namespace AbsoluteHodge

open Matrix Cardinal OAI.NumberTheory.Transcendence Groups MumfordTate

variable {k : Type} [Field k] [Algebra ℚ k]

/-- Extend a change of embeddings. The field need not be algebraically closed. -/
theorem extend_embedding (ht : Algebra.trdeg ℚ k < ℵ₀) (i t : k →ₐ[ℚ] ℂ) :
    ∃ σ : ℂ ≃ₐ[ℚ] ℂ, σ.toAlgHom.comp i = t := by
  have hr : Algebra.trdeg ℚ i.fieldRange < ℵ₀ := i.equivFieldRange.trdeg_eq ▸ ht
  obtain ⟨σ, hσ⟩ := Fields.exists_extend
    (t.comp i.equivFieldRange.symm.toAlgHom) (Or.inl hr)
  refine ⟨σ, AlgHom.ext fun a => ?_⟩
  have h := hσ (i.equivFieldRange a)
  change σ (i a) = t (i.equivFieldRange.symm (i.equivFieldRange a)) at h
  rw [AlgEquiv.symm_apply_apply] at h
  exact h

theorem descend_column {n : Type} (i : k →ₐ[ℚ] ℂ) (z : n → ℂ)
    (h : ∀ σ : ℂ ≃ₐ[ℚ] ℂ, σ.toAlgHom.comp i = i → σ ∘ z = z) :
    ∃! d : n → k, i ∘ d = z := by
  have he (a : n) : ∃ y, i y = z a := by
    change z a ∈ i.fieldRange
    apply (Fields.fixed_iff_mem i.fieldRange _).mp
    intro σ
    have hσ : (σ.restrictScalars ℚ).toAlgHom.comp i = i := by
      apply AlgHom.ext
      intro x
      exact σ.commutes (i.equivFieldRange x)
    exact congrFun (h (σ.restrictScalars ℚ) hσ) a
  choose d hd using he
  exact ⟨d, funext hd, fun y hy => funext fun a =>
    i.injective ((congrFun hy a).trans (hd a).symm)⟩

variable {n : Type} [Fintype n] [DecidableEq n]

theorem recover {F : Type} [Field F] [CharZero F] (A : GL n F)
    {v w : n → ℚ} (h : A.val *ᵥ vecMap (algebraMap ℚ F) v =
      A.val *ᵥ vecMap (algebraMap ℚ F) w) : v = w := by
  have eq := congrArg (fun x => A⁻¹.val *ᵥ x) h
  rw [mulVec_mulVec, mulVec_mulVec, Units.inv_mul, one_mulVec, one_mulVec] at eq
  exact vecMap_injective _ eq

/-- One rational Hodge vector for every embedding simultaneously represents
the de Rham column over k and all the fixed étale columns. In particular,
the choice of extension to an automorphism cannot change that vector. -/
theorem paired_descent
    (ht : Algebra.trdeg ℚ k < ℵ₀) (i : k →ₐ[ℚ] ℂ)
    (P : (k →ₐ[ℚ] ℂ) → GL n ℂ)
    (T : (k →ₐ[ℚ] ℂ) → (p : Nat.Primes) → GL n ℚ_[p])
    (H : (k →ₐ[ℚ] ℂ) → (n → ℚ) → Prop) (v : n → ℚ)
    (hp : ∀ σ : ℂ ≃ₐ[ℚ] ℂ, ∃ w : n → ℚ, H (σ.toAlgHom.comp i) w ∧
      (P (σ.toAlgHom.comp i)).val *ᵥ vecMap (algebraMap ℚ ℂ) w =
        σ ∘ ((P i).val *ᵥ vecMap (algebraMap ℚ ℂ) v) ∧
      ∀ p : Nat.Primes,
        (T (σ.toAlgHom.comp i) p).val *ᵥ vecMap (algebraMap ℚ ℚ_[p]) w =
        (T i p).val *ᵥ vecMap (algebraMap ℚ ℚ_[p]) v) :
    ∃! d : n → k, i ∘ d = (P i).val *ᵥ vecMap (algebraMap ℚ ℂ) v ∧
      ∀ t : k →ₐ[ℚ] ℂ, ∃! w : n → ℚ, H t w ∧
        (P t).val *ᵥ vecMap (algebraMap ℚ ℂ) w = t ∘ d ∧
        ∀ p : Nat.Primes, (T t p).val *ᵥ vecMap (algebraMap ℚ ℚ_[p]) w =
          (T i p).val *ᵥ vecMap (algebraMap ℚ ℚ_[p]) v := by
  obtain ⟨d, hd, hu⟩ := descend_column i ((P i).val *ᵥ vecMap (algebraMap ℚ ℂ) v) (by
    intro σ hσ
    obtain ⟨w, _, hc, he⟩ := hp σ
    rw [hσ] at he hc
    have hw := recover _ (he ⟨2, Nat.prime_two⟩)
    rw [hw] at hc
    exact hc.symm)
  refine ⟨d, ⟨hd, ?_⟩, fun y hy => hu y hy.1⟩
  intro t
  obtain ⟨σ, rfl⟩ := extend_embedding ht i t
  obtain ⟨w, hw, hc, he⟩ := hp σ
  rw [← hd] at hc
  exact ⟨w, ⟨hw, hc, he⟩, fun y hy => recover _ (hy.2.1.trans hc.symm)⟩

end AbsoluteHodge
