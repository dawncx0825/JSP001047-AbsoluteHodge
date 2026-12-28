module
public import Bridge.CommonTransfer
public import OAI.NumberTheory.Transcendence.MumfordTate.Realization.Post

/-! Finite orbits on the sheets of a number field control the orbit
on restriction of scalars. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge
open Matrix AlgebraicGeometry OAI.NumberTheory.Transcendence Groups MumfordTate MumfordTate.Spec

variable {n : Type} [Fintype n] [DecidableEq n] {X : Sys ⊥ n}
    {K : Type} [Field K] [NumberField K] (he : X.Etale) (p : Nat.Primes) (v : n → ℂ)

include he in
theorem finite_of_sheets {V : (K →+* ℂ) → Type} (b : ∀ s, (n → ℂ) → V s)
    (hinj : Function.Injective (fun x s => b s x))
    (hf : ∀ s, (Set.range fun g : GalAt s =>
      b s ((X.rho p (resBot g.val)).val *ᵥ v)).Finite) :
    (Set.range fun γ => (X.rho p γ).val *ᵥ v).Finite := by
  classical
  let H := {g : GalC // ∀ s : K →+* ℂ, g.toRingHom.comp s = s}
  let orb (g : GalC) := (X.rho p (resBot g)).val *ᵥ v
  have small : (Set.range fun g : H => orb g.val).Finite := by
    apply Set.Finite.of_finite_image (f := fun x s => b s x) _ hinj.injOn
    apply (Set.Finite.pi' hf).subset
    rintro _ ⟨_,⟨g,rfl⟩,rfl⟩ s
    exact ⟨⟨g.val,fun x => DFunLike.congr_fun (g.property s) x⟩,rfl⟩
  let label (g : GalC) (s : K →+* ℂ) := g.toRingHom.comp s
  let I := Set.range label
  let rep (i : I) := Classical.choose i.property
  have hr (i : I) : label (rep i) = i.val := Classical.choose_spec i.property
  let act (i : I) (x : n → ℂ) := (X.rho p (resBot (rep i))).val *ᵥ x
  apply (Set.finite_iUnion (fun i : I => small.image (act i))).subset
  rintro _ ⟨γ,rfl⟩
  obtain ⟨g,rfl⟩ := resBot_surjective γ
  let i : I := ⟨label g,Set.mem_range_self _⟩
  let τ := rep i
  have hk (s : K →+* ℂ) : (τ⁻¹*g).toRingHom.comp s = s := by
    ext x
    have e : τ (s x) = g (s x) := DFunLike.congr_fun (congrFun (hr i) s) x
    change τ.symm (g (s x)) = s x
    rw [← e, τ.symm_apply_apply]
  refine Set.mem_iUnion.mpr ⟨i,_,⟨⟨_,hk⟩,rfl⟩,?_⟩
  change (X.rho p (resBot τ)).val *ᵥ ((X.rho p (resBot (τ⁻¹*g))).val *ᵥ v) = _
  have eq : resBot τ * resBot (τ⁻¹*g) = resBot g := by apply Subtype.ext; simp
  rw [mulVec_mulVec,← Units.val_mul,← he.map_mul,eq]

end AbsoluteHodge.Bridge
