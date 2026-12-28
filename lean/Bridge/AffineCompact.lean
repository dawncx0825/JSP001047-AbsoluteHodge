module
public import Bridge.AffineProduct
public import OAI.NumberTheory.Transcendence.Geo.Smooth.ProdOpen
public import OAI.NumberTheory.Transcendence.Geo.Proj.Projective
public import OAI.NumberTheory.Transcendence.Geo.Proj.BaseChange

/-! The exterior product of chosen compactifications works over
the original base ring, including both projective and open factors. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.Affine
open AlgebraicGeometry CategoryTheory
open OAI.NumberTheory.Transcendence SFT Cell PeriodBounds.GeometricFamilies
set_option maxHeartbeats 1100000

def pairProduct {S : Scheme.{0}} (X Y : SnPair S) : SnPair S := by
  let e := Finite.equivFin (X.Label ⊕ Y.Label)
  let : LinearOrder (X.Label ⊕ Y.Label) := LinearOrder.lift' e e.injective
  have pj : IsProjective (X.bar.prod Y.bar).π := by
    rw [← (SFT.fst X.bar Y.bar).over]
    have : IsProjective (SFT.fst X.bar Y.bar).hom :=
      IsProjective.of_isPullback (prod_pb X.bar Y.bar).flip Y.projective
    exact IsProjective.comp (SFT.fst X.bar Y.bar).hom X.bar.π
  exact {
    bar := X.bar.prod Y.bar
    Label := X.Label ⊕ Y.Label
    D := prodDivisor X.D Y.D
    snc := prodDivisor_snc X.snc Y.snc
    U := X.U.prod Y.U
    j := prodMap X.j Y.j
    range := prodDivisor_range X.range Y.range }

theorem compatible_product {A : Type} [CommRing A] (X Y : SNC A) :
    Compatible (single (X.U.prod Y.U)) := Compatible.single (pairProduct X Y)

#print axioms compatible_product
end AbsoluteHodge.Bridge.Affine
