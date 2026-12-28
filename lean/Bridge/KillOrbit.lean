module
public import AbsoluteHodge.Stabilizer

/-! A finite orbit in the complex coordinates of a single étale slot
becomes fixed over a finite Galois extension of ℚ. -/
@[expose] public section
namespace AbsoluteHodge.Bridge
open Matrix OAI.NumberTheory.Transcendence
open Groups Arith.Local MumfordTate

variable {n : Type} [Fintype n] [DecidableEq n] {X : Sys ⊥ n}
    (he : X.Etale) (p : Nat.Primes) (u : n → ℚ)
    (hf : (Set.range fun γ => (X.rho p γ).val *ᵥ vecMap (algebraMap ℚ ℂ) u).Finite)

include he hf in
theorem kill_orbit_galois :
    ∃ L : IntermediateField ℚ ℂ, NumberField L ∧ IsGalois ℚ L ∧
      ∀ σ : GK ⊥, σ.val ∈ GK L →
        (X.rho p σ).val *ᵥ vecMap (algebraMap ℚ ℂ) u = vecMap (algebraMap ℚ ℂ) u := by
  let v := vecMap (algebraMap ℚ ℚ_[p]) u
  have hv : vecMap (stdEmb p) v = vecMap (algebraMap ℚ ℂ) u := by
    unfold v
    rw [vecMap_vecMap,
      Subsingleton.elim ((stdEmb p).comp (algebraMap ℚ ℚ_[p])) (algebraMap ℚ ℂ)]
  have hmap (γ : GK ⊥) : vecMap (stdEmb p) ((X.rhoAdic p γ).val *ᵥ v) =
      (X.rho p γ).val *ᵥ vecMap (algebraMap ℚ ℂ) u := by
    rw [vecMap_mulVec, hv, ← he.map_rhoAdic]
    rfl
  have hfin : (Set.range fun γ => (X.rhoAdic p γ).val *ᵥ v).Finite := by
    apply Set.Finite.of_finite_image (f := vecMap (stdEmb p)) _ (vecMap_injective _).injOn
    apply hf.subset
    rintro _ ⟨_,⟨γ,rfl⟩,rfl⟩
    exact ⟨γ,(hmap γ).symm⟩
  obtain ⟨L,hL,hg,h,fix⟩ := simultaneous_extension (ι := Unit) (n := fun _ => n)
    (fun _ => X) (fun _ => he) p (fun _ => v) (fun _ => hfin)
  refine ⟨L,hL,hg,fun σ hσ => ?_⟩
  have hfix : (X.rhoAdic p σ).val *ᵥ v = v := fix ⟨σ.val,hσ⟩ ()
  exact (hmap σ).symm.trans ((congrArg (vecMap (stdEmb p)) hfix).trans hv)

include he hf in
theorem kill_orbit :
    ∃ L : IntermediateField ℚ ℂ, NumberField L ∧
      ∀ σ : GK ⊥, σ.val ∈ GK L →
        (X.rho p σ).val *ᵥ vecMap (algebraMap ℚ ℂ) u = vecMap (algebraMap ℚ ℂ) u := by
  obtain ⟨L,hL,_,h⟩ := kill_orbit_galois he p u hf
  exact ⟨L,hL,h⟩

end AbsoluteHodge.Bridge
