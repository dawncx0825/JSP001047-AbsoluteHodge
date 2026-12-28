module
public import Polar.Transport
public import Polar.Orbit
public import Polar.Uniform
public import Polar.AllMiddle
public import Polar.CrewPrefix
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PoGeo.Workshop

/-! Discharge the orbit-difference rule with the first two sections of Crew. -/
public section
namespace AbsoluteHodge.Polar
open OAI.NumberTheory.BirchSwinnertonDyer
open BSD Plate ExtQ Rzn TensorProduct Module Filter Sing CategoryTheory AlgebraicGeometry
open scoped Topology

theorem contractions_of_eligible {V : Type} [AddCommGroup V] [Module ℚ V]
    {X : Rzn V} (hx : X.Eligible) : Contractions X := by
  intro a ha e he
  obtain ⟨P, hP⟩ := P7.Box.carry P6.PoGeo.workshop hx a ha e he
  exact ⟨P, hP.hull, hP.le, hP.find⟩

variable {R : Type} [CommRing R] (X : QP R) (b : R →+* Qbar) (p : ℕ)

theorem polarized_orbit (pol : Polarization (weightZero X b p))
    (v : (Betti (X.pt (arch b)) ℚ).slice (2*(p:ℤ)))
    (hv : emb ℂ v ∈ (X.realizeN b (2*(p:ℤ))).F p) :
    (Set.range (fun g : fixer b => (weightZero X b p).ρ g.val (emb ℚ_[2] v))).Finite :=
  pol.finite_orbit (contractions_of_eligible (eligible_weightZero X b p))
    (acts_weightZero X b p) v (hodge_weightZero X b p hv)

theorem middle_kernel_orbit (hp : X.Proj) (hd : X.Dim (2*p))
    {W : Type} [AddCommGroup W] [Module ℚ W] {Y : Rzn W}
    {L : (Betti (X.pt (arch b)) ℚ).slice (2*(p:ℤ)) →ₗ[ℚ] W}
    (hL : (weightZero X b p).Hom Y L (seat b))
    (hprim : ∀ y, L.baseChange ℂ y = 0 →
      y ∈ (weightZero X b p).F 0 → changeV (starRingEnd ℂ) y ∈ (weightZero X b p).F 0 →
      y ≠ 0 → extended ℂ (middleDuality X b p hp hd).form.toLinearMap
        (changeV (starRingEnd ℂ) y) y ≠ 0)
    (v : (Betti (X.pt (arch b)) ℚ).slice (2*(p:ℤ)))
    (hv : emb ℂ v ∈ (X.realizeN b (2*(p:ℤ))).F p) (hlv : L v = 0) :
    (Set.range (fun g : fixer b => (weightZero X b p).ρ g.val (emb ℚ_[2] v))).Finite :=
  (middleDuality X b p hp hd).orbit_in_kernel
    (contractions_of_eligible (eligible_weightZero X b p))
    (acts_weightZero X b p) (nhds_le_seat b) hL hprim v (hodge_weightZero X b p hv) hlv


theorem ambient_finite (hp : X.Proj) (hd : X.Dim (2*p)) :
    ∃ (I : Type) (_ : Fintype I) (i : X ⟶ QP.ps R I),
    IsClosedImmersion i.hom.scheme.left ∧
    ∀ v : (Betti (X.pt (arch b)) ℚ).slice (2*(p:ℤ)),
      emb ℂ v ∈ (X.realizeN b (2*(p:ℤ))).F p →
      (∀ z, ambientCup i b p z v = 0) → geometricOrbitFinite X b p v :=
  projective_common X b p hp hd (contractions_of_eligible (eligible_weightZero X b p))

theorem ambient_test (hp : X.Proj) (hd : X.Dim (2*p)) :
    ∃ (I : Type) (_ : Fintype I) (i : X ⟶ QP.ps R I),
    IsClosedImmersion i.hom.scheme.left ∧
    ∀ v : (Betti (X.pt (arch b)) ℚ).slice (2*(p:ℤ)),
      emb ℂ v ∈ (X.realizeN b (2*(p:ℤ))).F p →
      ((∀ᶠ σ in 𝓝 1, (weightZero X b p).ρ σ (emb ℚ_[2] v) = emb ℚ_[2] v) ↔
        Intertwines (((QP.ps R I).realizeN b 2).twist 0)
          ((X.realize b).twist (0+(p:ℤ))) (ambientCup i b p) v) :=
  projective_test X b p hp hd (contractions_of_eligible (eligible_weightZero X b p))


/-- Every specified rational Hodge class over an algebraic point has
finite orbit for the geometric dyadic action with its Tate twist. -/
theorem hodge_orbit (hp : X.Proj)
    (v : (Betti (X.pt (arch b)) ℚ).slice (2*(p:ℤ)))
    (hv : emb ℂ v ∈ (X.realizeN b (2*(p:ℤ))).F p) :
    geometricOrbitFinite X b p v :=
  orbit_of_rule X b p (fun hx => contractions_of_eligible hx) hp v hv

local notation "V" => DG.slice (Betti (X.pt (arch b)) ℚ) (2*(p:ℤ))
local notation "Z" => weightZero X b p

theorem hodge_local (hp : X.Proj) (v : V) (hv : emb ℂ v ∈ (Z).F 0) :
    ∀ᶠ g in 𝓝 1, (Z).rhoC g (emb ℂ v) = emb ℂ v := by
  apply local_of_rule X b p (fun h => contractions_of_eligible h) hp v
  simpa only [weightZero, twist_F, zero_add] using hv

/-- The same finite Galois extension works for every rational Hodge class
in this degree, including after prescribing a finite field of definition. -/
theorem hodge_field (hp : X.Proj) (K : IntermediateField ℚ Qbar) [FiniteDimensional ℚ K] :
    ∃ L : FiniteGaloisIntermediateField ℚ Qbar, K ≤ L.toIntermediateField ∧
      ∀ g ∈ L.toIntermediateField.fixingSubgroup, ∀ v : V,
        emb ℂ v ∈ (X.realizeN b (2*(p:ℤ))).F p →
        cycl₂ g ^ (p : ℤ) • (X.gact b ℚ_[2] g).slice (2*(p:ℤ))
          (inflateN (X.pt (arch b)) ℚ_[2] (2*(p:ℤ)) (emb ℚ_[2] v)) =
          inflateN (X.pt (arch b)) ℚ_[2] (2*(p:ℤ)) (emb ℚ_[2] v) := by
  obtain ⟨L, hL, h⟩ := uniform_field (Z) (hodge_local X b p hp) K
  refine ⟨L, hL, fun g hg v hv => ?_⟩
  have e := congrArg (inflateN (X.pt (arch b)) ℚ_[2] (2*(p:ℤ)))
    (h g hg v (hodge_weightZero X b p hv))
  simpa only [weightZero, twist_ρ, LinearMap.smul_apply, map_smul, X.inflateN_realizeN_ρ] using e

/-- Rationality of the local fixed space is used only for the converse
and for extension to arbitrary complex coefficients. -/
theorem hodge_span_complex (hp : X.Proj) (x : ℂ ⊗[ℚ] V) :
    x ∈ (hodgeSpace (Z)).baseChange ℂ ↔ ∀ᶠ g in 𝓝 1, (Z).rhoC g x = x := by
  obtain ⟨P, hP, le⟩ := P6.Higher.fixed_rational (eligible_weightZero X b p)
  have eq : hodgeSpace (Z) = P := by
    apply le_antisymm
    · intro v hv
      exact (emb_mem ℂ).mp ((hP _).mpr (hodge_local X b p hp v hv))
    · intro v hv
      exact le ((emb_mem ℂ).mpr hv)
  rw [eq]
  exact hP x

theorem hodge_span_dyadic (hp : X.Proj) (x : ℚ_[2] ⊗[ℚ] V) :
    x ∈ (hodgeSpace (Z)).baseChange ℚ_[2] ↔ ∀ᶠ g in 𝓝 1, (Z).ρ g x = x := by
  rw [← changeV_mem dy _ x, changeS_baseChange, hodge_span_complex X b p hp]
  apply eventually_congr
  filter_upwards with g
  rw [rhoC_changeV, (changeV_injective dy).eq_iff]

end AbsoluteHodge.Polar
