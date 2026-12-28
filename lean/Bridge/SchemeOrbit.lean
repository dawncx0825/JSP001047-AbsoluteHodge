module
public import Bridge.Scheme
public import Bridge.NumberField
public import Bridge.Span

/-! The original finite-type scheme enters through its structure morphism.
The realizations in these conclusions are those of BSD Plate. -/
public section
namespace AbsoluteHodge.Bridge
open OAI.NumberTheory.BirchSwinnertonDyer
open BSD Plate ExtQ Rzn Module Filter Sing AbsoluteHodge.Polar AlgebraicGeometry

variable {R : Type} [CommRing R] (X : SchFT R) (hs : Smooth X.π) (hp : IsProjective X.π)

theorem scheme_orbit (b : R →+* Qbar) (p : ℕ)
    (v : ((asQP X hs hp).B (arch b) ℚ).slice (2*(p:ℤ)))
    (hv : emb ℂ v ∈ ((asQP X hs hp).realizeN b (2*(p:ℤ))).F p) :
    geometricOrbitFinite (asQP X hs hp) b p v :=
  hodge_orbit (asQP X hs hp) b p (asQP_proj X hs hp) v hv

variable {K : Type} [Field K] [Algebra ℚ K] [FiniteDimensional ℚ K]
    (Y : SchFT K) (hy : Smooth Y.π) (hP : IsProjective Y.π) (p : ℕ)

theorem scheme_field :
    ∃ L : FiniteGaloisIntermediateField ℚ Qbar, ∀ (i : K →ₐ[ℚ] ℂ),
      (point i).fieldRange ≤ L.toIntermediateField ∧
      ∀ g ∈ L.toIntermediateField.fixingSubgroup,
        let b := (point i).toRingHom
        let Z := asQP Y hy hP
        ∀ v : (Z.B (arch b) ℚ).slice (2*(p:ℤ)),
          emb ℂ v ∈ (Z.realizeN b (2*(p:ℤ))).F p →
          cycl₂ g ^ (p : ℤ) • (Z.gact b ℚ_[2] g).slice (2*(p:ℤ))
            (inflateN (Z.pt (arch b)) ℚ_[2] (2*(p:ℤ)) (emb ℚ_[2] v)) =
            inflateN (Z.pt (arch b)) ℚ_[2] (2*(p:ℤ)) (emb ℚ_[2] v) :=
  hodge_finite_extension _ p (asQP_proj Y hy hP)

end AbsoluteHodge.Bridge
