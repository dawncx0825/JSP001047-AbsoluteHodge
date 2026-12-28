module
public import Polar.Ambient

/-! Choose one embedding before quantifying over the rational classes. -/
public section
namespace AbsoluteHodge.Polar
open OAI.NumberTheory.BirchSwinnertonDyer
open BSD Plate ExtQ Rzn TensorProduct Module Filter Sing CategoryTheory AlgebraicGeometry
open scoped Topology Common.Analytic

variable {R : Type} [CommRing R] (X : QP R) (b : R →+* Qbar) (p : ℕ)

@[expose] def geometricOrbitFinite (v : (Betti (X.pt (arch b)) ℚ).slice (2*(p:ℤ))) : Prop :=
  (Set.range (fun g : fixer b => cycl₂ g.val ^ (p : ℤ) •
    (X.gact b ℚ_[2] g.val).slice (2*(p:ℤ))
      (inflateN (X.pt (arch b)) ℚ_[2] (2*(p:ℤ)) (emb ℚ_[2] v)))).Finite

theorem projective_common (hp : X.Proj) (hd : X.Dim (2*p))
    (rule : Contractions (weightZero X b p)) :
    ∃ (I : Type) (_ : Fintype I) (i : X ⟶ QP.ps R I),
    IsClosedImmersion i.hom.scheme.left ∧
    ∀ v : (Betti (X.pt (arch b)) ℚ).slice (2*(p:ℤ)),
      emb ℂ v ∈ (X.realizeN b (2*(p:ℤ))).F p →
      (∀ z, ambientCup i b p z v = 0) → geometricOrbitFinite X b p v := by
  obtain ⟨I, hi, i, hc, g, a, he⟩ := exists_fs_cup X hp b
  exact ⟨I, hi, i, hc, fun v hv h =>
    to_gact X b p v (common_orbit i b p hp hd rule g a he v hv h)⟩

end AbsoluteHodge.Polar
