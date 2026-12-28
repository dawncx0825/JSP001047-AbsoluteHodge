module
public import Bridge.CurveInvariant
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Bar.Bouquet

/-! Apply the bouquet criterion to any smooth affine curve. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge
open AlgebraicGeometry CategoryTheory
open OAI.NumberTheory.BirchSwinnertonDyer.BSD
open Common Plate
open scoped Common.Analytic

variable {R : Type} [CommRing R] {k K : Type} [Field k] [Field K]
  {a : k →+* R} {r : k →+* K}
  (Z : QP R) (hZ : Z.Proj) (ha : a.Smooth)
  (j : (Sch.spec a).pt r) (t : K →+* ℂ)

theorem affine_curve_invariant_iff [(Sch.spec a).IsAffineCurve]
    (n : ℤ) (v : ((Z.bc j.1).B t ℚ).slice n) :
    (∃ w : ((Z.restrict a ha).B (t.comp r) ℚ).slice n,
      ((Z.fiberRestrict a ha j).B t ℚ).slice n w = v) ↔
      ∀ γ : PathQ ((Sch.spec a).map t rfl j) ((Sch.spec a).map t rfl j),
        ((hZ.woven.threaded (Param.spec a (t.comp r))).motionQ ℚ γ).slice n v = v :=
  curve_invariant_iff Z hZ ha j t (Bar.curve_isBouquet _ _) n v

end AbsoluteHodge.Bridge
