module
public import Polar.Dyadic
public import Polar.Opposed

/-! A locally fixed test vector may be chosen separately for each fixed
vector in the middle Hodge component. No definiteness on the whole space
or invariance of conjugation under the Galois action is required. -/

public section
namespace AbsoluteHodge.Polar
open OAI.NumberTheory.BirchSwinnertonDyer
open BSD Plate ExtQ Rzn TensorProduct Module Filter Sing
open scoped Topology

/-- A witness pairing nontrivially with the conjugate contradicts the
orthogonality of all fixed vectors to the entire orbit-difference hull. -/
theorem Duality.fixed_of_witness {V : Type} [AddCommGroup V] [Module ℚ V] {X : Rzn V}
    (D : Duality X) (rule : Contractions X)
    (sep : ∀ P : Submodule ℚ V, P.baseChange ℂ ≤ X.F 0 → Disjoint (P.baseChange ℂ) (X.F 1))
    (h : ∀ y ∈ X.F 0, changeV (starRingEnd ℂ) y ∈ X.F 0 → y ≠ 0 →
      (∀ᶠ g in 𝓝 1, X.rhoC g y = y) →
      ∃ z, (∀ᶠ g in 𝓝 1, X.rhoC g z = z) ∧
        extended ℂ D.form.toLinearMap (changeV (starRingEnd ℂ) y) z ≠ 0)
    (v : V) (hv : emb ℂ v ∈ X.F 0) :
    ∀ᶠ g in 𝓝 1, X.rhoC g (emb ℂ v) = emb ℂ v := by
  have := X.finite
  obtain ⟨P, hull, le, find⟩ := rule _ D.coeval_fixed _ (D.annihilate hv)
  rw [tug_coevaluation] at hull
  have hP : P = ⊥ := by
    by_contra hn
    obtain ⟨y, hy, ne, fy⟩ := find (sep P le) hn
    have hcy := conj_mem_baseChange (changeV (starRingEnd ℂ)) (changeV_emb _) P hy
    obtain ⟨z, fz, nz⟩ := h y (le hy) (le hcy) ne fy
    exact nz (radical_of_fixed (A := fun g => X.rhoC g) hull D.iso_complex fz _ hcy)
  filter_upwards [(hull ⊥).mp (by simp [hP])] with g hg
  exact sub_eq_zero.mp hg

/-- For the projective realization the needed separation comes from purity. -/
theorem orbit_of_witness {R : Type} [CommRing R] (X : QP R) (b : R →+* Qbar)
    (p : ℕ) (hp : X.Proj)
    (D : Duality (weightZero X b p)) (rule : Contractions (weightZero X b p))
    (h : ∀ y ∈ (weightZero X b p).F 0, changeV (starRingEnd ℂ) y ∈ (weightZero X b p).F 0 →
      y ≠ 0 → (∀ᶠ g in 𝓝 1, (weightZero X b p).rhoC g y = y) →
      ∃ z, (∀ᶠ g in 𝓝 1, (weightZero X b p).rhoC g z = z) ∧
        extended ℂ D.form.toLinearMap (changeV (starRingEnd ℂ) y) z ≠ 0)
    (v : (Betti (X.pt (arch b)) ℚ).slice (2*(p:ℤ)))
    (hv : emb ℂ v ∈ (X.realizeN b (2*(p:ℤ))).F p) :
    (Set.range (fun g : fixer b => (weightZero X b p).ρ g.val (emb ℚ_[2] v))).Finite :=
  finite_of_local (acts_weightZero X b p) v
    (D.fixed_of_witness rule (disjoint_weightZero X b p hp) h v (hodge_weightZero X b p hv))

end AbsoluteHodge.Polar
