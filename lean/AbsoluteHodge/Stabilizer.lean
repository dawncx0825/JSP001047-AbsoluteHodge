module

public import AbsoluteHodge.Recovery

/-! # A single finite Galois extension for a finite family of classes

Only the orbits at one prime are used. The extension can be chosen
simultaneously for a basis. The systems may have different ranks. -/

public section
namespace AbsoluteHodge

open Matrix Filter OAI.NumberTheory.Transcendence Groups MumfordTate
open scoped Topology

variable {K : IntermediateField ℚ ℂ} [NumberField K]

private theorem fiber_mem {G A : Type*} [TopologicalSpace G] [TopologicalSpace A]
    [T1Space A] {f : G → A} (hf : Continuous f) (hs : (Set.range f).Finite) (g : G) :
    ∀ᶠ h in 𝓝 g, f h = f g := by
  have h : (Set.range f \ {f g})ᶜ ∈ 𝓝 (f g) :=
    (show (Set.range f \ {f g}).Finite from hs.sdiff).isClosed.isOpen_compl.mem_nhds (by simp)
  filter_upwards [hf.continuousAt h] with x hx
  exact Classical.byContradiction fun hn => hx ⟨⟨x, rfl⟩, hn⟩

theorem simultaneous_extension {ι : Type} [Finite ι] {n : ι → Type}
    [∀ j, Fintype (n j)] [∀ j, DecidableEq (n j)]
    (X : ∀ j, Sys K (n j)) (he : ∀ j, (X j).Etale)
    (p : Nat.Primes) (u : ∀ j, n j → ℚ_[p])
    (hf : ∀ j, (Set.range fun g => ((X j).rhoAdic p g).val *ᵥ u j).Finite) :
    ∃ L : IntermediateField ℚ ℂ, NumberField L ∧ IsGalois ℚ L ∧
      ∃ h : K ≤ L, ∀ g : GK L, ∀ j,
        ((X j).rhoAdic p (Subgroup.inclusion (GK_antitone h) g)).val *ᵥ u j = u j := by
  apply exists_galois_GK_subset' K (s := {g | ∀ j, ((X j).rhoAdic p g).val *ᵥ u j = u j})
  apply eventually_all.mpr
  intro j
  have h := fiber_mem ((Units.continuous_val.comp
    ((he j).continuous_rhoAdic p)).matrix_mulVec continuous_const) (hf j) 1
  simpa only [Function.comp_apply, (he j).rhoAdic_one, Units.val_one, one_mulVec] using h

variable {n m : Type} [Fintype n] [DecidableEq n] {X : Sys ⊥ n}
    (L : IntermediateField ℚ ℂ) [NumberField L] [IsGalois ℚ L]

/-- Two Galois elements with the same restriction to L give the same
translate if the class is fixed over L. -/
theorem same_translate (he : X.Etale) (p : Nat.Primes) (u : n → ℚ_[p])
    (hf : ∀ g : GK ⊥, g.val ∈ GK L → (X.rhoAdic p g).val *ᵥ u = u)
    (g h : GK ⊥) (e : restrictK L g.val = restrictK L h.val) :
    (X.rhoAdic p g).val *ᵥ u = (X.rhoAdic p h).val *ᵥ u := by
  have hk : (h⁻¹ * g).val ∈ GK L := by
    rw [← ker_restrictK, MonoidHom.mem_ker, Subgroup.coe_mul, Subgroup.coe_inv,
      map_mul, map_inv, e, inv_mul_cancel]
  calc
    _ = (X.rhoAdic p (h * (h⁻¹ * g))).val *ᵥ u := by rw [mul_inv_cancel_left]
    _ = _ := by rw [he.rhoAdic_mul, Units.val_mul, ← mulVec_mulVec, hf _ hk]

theorem orbit_of_extension (he : X.Etale) (p : Nat.Primes) (u : n → ℚ_[p])
    (hf : ∀ g : GK ⊥, g.val ∈ GK L → (X.rhoAdic p g).val *ᵥ u = u) :
    (Set.range fun g => (X.rhoAdic p g).val *ᵥ u).Finite := by
  have ht : Function.Surjective (fun g : GK ⊥ => restrictK L g.val) := by
    intro x
    obtain ⟨g,hg⟩ := restrictK_surjective L x
    exact ⟨⟨g, by simp⟩,hg⟩
  choose r hr using ht
  apply (Set.finite_range (fun x => (X.rhoAdic p (r x)).val *ᵥ u)).subset
  rintro _ ⟨g, rfl⟩
  exact ⟨_, same_translate L he p u hf _ g (hr (restrictK L g.val))⟩

end AbsoluteHodge
