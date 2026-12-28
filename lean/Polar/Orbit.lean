module
public import Polar.AllDegree
public import Polar.Above
public import Polar.Pieces
public import Polar.LocalPieces

/-! Assemble all dimensions. The only abstract input left here is the
contraction rule for eligible realizations, discharged in Family. -/
public section
namespace AbsoluteHodge.Polar
open OAI.NumberTheory.BirchSwinnertonDyer
open BSD Plate ExtQ Rzn TensorProduct Module Filter Sing
open scoped Topology

variable {R : Type} [CommRing R] (X : QP R) (b : R →+* Qbar) (p : ℕ)

theorem orbit_of_rule
    (rule : ∀ {V : Type} [AddCommGroup V] [Module ℚ V] {Z : Rzn V},
      Z.Eligible → Contractions Z)
    (hp : X.Proj) (v : (Betti (X.pt (arch b)) ℚ).slice (2*(p:ℤ)))
    (hv : emb ℂ v ∈ (X.realizeN b (2*(p:ℤ))).F p) :
    geometricOrbitFinite X b p v := by
  refine pieces_orbit X b p hp ?_ v hv
  intro Y d hY hd u hu
  by_cases h : d < p
  · exact above_orbit Y b p d hY hd h u
  let q := d-p
  have e : p+q = d := by omega
  have dim : Y.Dim (p+q) := e.symm ▸ hd
  apply to_gact Y b p u
  apply finite_of_local (acts_weightZero Y b p)
  exact all_degree_local Y b p q hY dim
    (rule ((eligible_weightZero Y b p).prod (eligible_weightZero Y b q))) u hu

theorem local_of_rule
    (rule : ∀ {V : Type} [AddCommGroup V] [Module ℚ V] {Z : Rzn V},
      Z.Eligible → Contractions Z)
    (hp : X.Proj) (v : (Betti (X.pt (arch b)) ℚ).slice (2*(p:ℤ)))
    (hv : emb ℂ v ∈ (X.realizeN b (2*(p:ℤ))).F p) :
    ∀ᶠ g in 𝓝 1, (weightZero X b p).rhoC g (emb ℂ v) = emb ℂ v := by
  refine pieces_local X b p hp ?_ v hv
  intro Y d hY hd u hu
  by_cases h : d < p
  · simp [above_zero Y b p d hY hd h u]
  let q := d-p
  have e : p+q = d := by omega
  have dim : Y.Dim (p+q) := e.symm ▸ hd
  exact all_degree_local Y b p q hY dim
    (rule ((eligible_weightZero Y b p).prod (eligible_weightZero Y b q))) u hu

end AbsoluteHodge.Polar
