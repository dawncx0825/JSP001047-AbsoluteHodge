module
public import Bridge.CurveInvariantAffine
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.OpenImpl
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Sch.AffineSpace

/-! Étale integral affine charts over the line are admissible curve bases.
The standard smooth presentation is the one in BSD.Common.Sch.Regular. -/
@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace AbsoluteHodge.Bridge
open AlgebraicGeometry CategoryTheory Polynomial
open OAI.NumberTheory.BirchSwinnertonDyer.BSD Common Plate

variable (k : Type) [Field k] (R : Type) [CommRing R]
  [Algebra k[X] R] [Algebra.Etale k[X] R]

theorem curve_dim : SmoothOfRelativeDimension 1
    (spMap ((algebraMap k[X] R).comp (algebraMap k k[X]))) := by
  have : Etale (spMap (algebraMap k[X] R)) :=
    (HasRingHomProperty.Spec_iff (P := @Etale)).mpr
      (RingHom.etale_algebraMap.mpr inferInstance)
  have : SmoothOfRelativeDimension 1 (spMap (algebraMap k k[X])) := by
    apply (HasRingHomProperty.Spec_iff (P := @SmoothOfRelativeDimension 1)).mpr
    apply RingHom.locally_of RingHom.isStandardSmoothOfRelativeDimension_respectsIso
    let e := MvPolynomial.uniqueAlgEquiv k Unit
    have h : RingHom.IsStandardSmoothOfRelativeDimension 1
        (algebraMap k (MvPolynomial Unit k)) := by
      simpa using Sch.AffineSpace.standard_C (R := k) (ι := Unit)
    rw [← e.toAlgHom.comp_algebraMap]
    exact RingHom.isStandardSmoothOfRelativeDimension_respectsIso.1 _ e.toRingEquiv h
  rw [spMap_comp]
  exact smoothOfRelativeDimension_comp 0 1 _ _

theorem curve_isAffineCurve [IsAlgClosed k] [IsDomain R] :
    (Sch.spec ((algebraMap k[X] R).comp (algebraMap k k[X]))).IsAffineCurve := by
  let a := (algebraMap k[X] R).comp (algebraMap k k[X])
  let U := Sch.spec a
  have hs : SmoothOfRelativeDimension 1 U.scheme.hom :=
    (Sch.prop_model_iff (@SmoothOfRelativeDimension 1) (Sch.specModel a) U.model).mp (curve_dim k R)
  have hi : AlgebraicGeometry.IsIntegral U.scheme.left := by
    let e := (Over.forget _).mapIso (Sch.compareModel U.model (Sch.specModel a))
    have : AlgebraicGeometry.IsIntegral ((Over.forget _).obj (Sch.specModel a).obj) :=
      inferInstanceAs (AlgebraicGeometry.IsIntegral (Spec (.of R)))
    exact AlgebraicGeometry.IsIntegral.of_isIso e.inv
  have := SmoothOfRelativeDimension.smooth 1 U.scheme.hom
  have := Sch.geomIntAC U
  refine ⟨?_,hs,?_⟩
  · exact (Sch.prop_model_iff (@IsAffineHom) (Sch.specModel a) U.model).mp
      (inferInstanceAs (IsAffineHom (spMap a)))

  · constructor
    intro L _ i Z g h hpb
    have := GeometricallyIntegral.geometrically_isIntegral (f := U.scheme.hom) _ _ _ hpb
    infer_instance

end AbsoluteHodge.Bridge
