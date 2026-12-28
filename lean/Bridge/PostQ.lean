module

import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import OAI.NumberTheory.Transcendence.MumfordTate.Realization.Post
public import OAI.NumberTheory.Transcendence.Geo.Proj.Projective

/-! # A smooth projective scheme over ℚ with specified Betti components -/

@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge

open AlgebraicGeometry CategoryTheory OAI.NumberTheory.Transcendence

variable {K : Type} [Field K] [NumberField K] (Y : SchFT K)

attribute [local instance] Cell.sftQ

abbrev postQ : SchFT ℚ := Y.post (Sp.map (algebraMap ℚ K))

abbrev toPostQ :
    Cell.Along (Cell.single Y) (Cell.single (postQ Y)) (Sp.map (algebraMap ℚ K)) :=
  Cell.Along.single _ (𝟙 Y.X) (by simp [postQ])

theorem smooth_postQ (hs : Smooth Y.π) : Smooth (postQ Y).π := by
  have := Algebra.FormallyEtale.of_isSeparable ℚ K
  have : Algebra.FinitePresentation ℚ K := Algebra.FinitePresentation.of_finiteType.mp inferInstance
  have : Algebra.Etale ℚ K := {}
  have : Etale (Sp.map (algebraMap ℚ K)) :=
    HasRingHomProperty.Spec_iff.mpr (RingHom.etale_algebraMap.mpr inferInstance)
  exact inferInstanceAs (Smooth (Y.π ≫ Sp.map (algebraMap ℚ K)))

theorem projective_postQ (hp : IsProjective Y.π) : IsProjective (postQ Y).π := by
  have : IsFinite (Sp.map (algebraMap ℚ K)) :=
    (IsFinite.SpecMap_iff _).mpr (RingHom.finite_algebraMap.mpr inferInstance)
  have : IsProjective (Sp.map (algebraMap ℚ K)) := .of_finite _
  exact inferInstanceAs (IsProjective (Y.π ≫ Sp.map (algebraMap ℚ K)))

variable (R : Type) [CommRing R] (i : ℤ)

local notation "q" => (Sp.pt (AlgHom.toRingHom (Algebra.ofId ℚ ℂ)))

/-- Forgetting the number field splits rationally, and even over arbitrary
coefficients, into the Betti groups at the individual embeddings. -/
theorem bijective_postQ :
    Function.Bijective (fun x (s : K →+* ℂ) =>
      ((toPostQ Y).pullB R i (Subsingleton.elim _ q) x : (Cell.single Y).HB (Sp.pt s) R i)) := by
  let u := Sp.map (algebraMap ℚ K)
  let e := Cell.mapSingleIso (SFT.postFunctor u) Y
  have h : toPostQ Y = ((Cell.single Y).toPost u).rcomp e.hom :=
    Cell.Along.single_toPost u Y
  let E := (Cell.pullBIso q R i e).trans ((Cell.single Y).postQB q R i)
  suffices (fun x (s : K →+* ℂ) =>
      ((toPostQ Y).pullB R i (Subsingleton.elim _ q) x : (Cell.single Y).HB (Sp.pt s) R i)) = E by
    rw [this]
    exact E.bijective
  funext x s
  erw [h,Cell.Along.pullB_rcomp]
  rfl

/-- Extend a single Betti class by zero on all other branches. -/
theorem exists_postQ (s : K →+* ℂ) (v : (Cell.single Y).HB (Sp.pt s) R i) :
    ∃ x : (Cell.single (postQ Y)).HB q R i,
      (toPostQ Y).pullB R i (s := Sp.pt s) (Subsingleton.elim _ q) x = v ∧
      ∀ t : K →+* ℂ, t ≠ s →
        (toPostQ Y).pullB R i (s := Sp.pt t) (Subsingleton.elim _ q) x = 0 := by
  classical
  obtain ⟨x,hx⟩ := (bijective_postQ Y R i).surjective (Pi.single s v)
  refine ⟨x, (congrFun hx s).trans (Pi.single_eq_same _ _), fun t ht => ?_⟩
  exact (congrFun hx t).trans (Pi.single_eq_of_ne ht _)

end AbsoluteHodge.Bridge

