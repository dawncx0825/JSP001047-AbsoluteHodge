module
public import Polar.RealForm
public import Polar.GeoOrbit
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Hodge.Shift
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.RealizeHodge
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Structure

/-! A rational subspace in the middle Hodge filtration cannot meet the
next step. This uses separation and conjugation properties of the actual
projective realization, without a choice of polarization. -/

public section
namespace AbsoluteHodge.Polar
open OAI.NumberTheory.BirchSwinnertonDyer
open BSD Plate ExtQ Rzn TensorProduct Sing

/-- In weight `2*p`, conjugating an element of the next filtration step
puts it in `G (p+1)`, while rationality keeps it in `F p`. -/
theorem disjoint_twist_of_pure {V : Type} [AddCommGroup V] [Module ℚ V]
    (Z : Rzn V) (p : ℤ) (hp : Z.H.IsPure (2*p))
    (hc : Z.H.Into Z.H.swap (changeV (starRingEnd ℂ)))
    (P : Submodule ℚ V) (hP : P.baseChange ℂ ≤ (Z.twist p).F 0) :
    Disjoint (P.baseChange ℂ) ((Z.twist p).F 1) := by
  rw [twist_F, zero_add] at hP
  rw [twist_F]
  have sep := hp.sep_iff.mp Z.good.sep p
  rw [show 2*p + 1 - p = 1 + p by omega] at sep
  refine Submodule.disjoint_def.mpr ?_
  intro y hy hf
  have hcy := conj_mem_baseChange (changeV (starRingEnd ℂ)) (changeV_emb _) P hy
  have h : changeV (starRingEnd ℂ) y ∈ Z.H.F p ⊓ Z.H.G (1+p) :=
    ⟨hP hcy, hc.f _ hf⟩
  rw [sep, Submodule.mem_bot] at h
  exact (map_eq_zero_iff _ (changeV_injective _)).mp h

/-- Disjointness required by `Flutter.find` on the Tate twist of the
degree `2*p` cohomology of a smooth projective variety. -/
theorem disjoint_weightZero {R : Type} [CommRing R] (X : QP R) (b : R →+* Qbar)
    (p : ℕ) (hp : X.Proj)
    (P : Submodule ℚ ((Betti (X.pt (arch b)) ℚ).slice (2*(p:ℤ))))
    (hP : P.baseChange ℂ ≤ (weightZero X b p).F 0) :
    Disjoint (P.baseChange ℂ) ((weightZero X b p).F 1) :=
  disjoint_twist_of_pure (X.realizeN b _) p (QP.Estimates.pure X b _ hp) (X.bar_realizeN b _) P hP

end AbsoluteHodge.Polar
