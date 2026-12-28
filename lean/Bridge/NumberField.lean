module
public import Bridge.Simultaneous
public import Polar.Family

/-! The simultaneous finite-extension conclusion over a number field. -/
public section
namespace AbsoluteHodge.Bridge
open OAI.NumberTheory.BirchSwinnertonDyer
open BSD Plate ExtQ Rzn Module Filter Sing AbsoluteHodge.Polar
open scoped Topology

variable {K : Type} [Field K] [Algebra ℚ K] [FiniteDimensional ℚ K]
    (X : QP K) (p : ℕ)

theorem hodge_finite_extension (hp : X.Proj) :
    ∃ L : FiniteGaloisIntermediateField ℚ Qbar, ∀ (i : K →ₐ[ℚ] ℂ),
      (point i).fieldRange ≤ L.toIntermediateField ∧
      ∀ g ∈ L.toIntermediateField.fixingSubgroup,
        let b := (point i).toRingHom
        ∀ v : (Betti (X.pt (arch b)) ℚ).slice (2*(p:ℤ)),
          emb ℂ v ∈ (X.realizeN b (2*(p:ℤ))).F p →
          cycl₂ g ^ (p : ℤ) • (X.gact b ℚ_[2] g).slice (2*(p:ℤ))
            (inflateN (X.pt (arch b)) ℚ_[2] (2*(p:ℤ)) (emb ℚ_[2] v)) =
            inflateN (X.pt (arch b)) ℚ_[2] (2*(p:ℤ)) (emb ℚ_[2] v) :=
  simultaneous_of_local X p (fun b => hodge_local X b p hp)

end AbsoluteHodge.Bridge
