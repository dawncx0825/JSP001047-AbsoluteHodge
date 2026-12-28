module
public import Polar.GeoOrbit
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Geometric
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Realize
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.QP.Purity

/-! Middle Poincaré duality has no positivity hypothesis. Its target
Tate twist cancels the two source twists exactly. -/
@[expose] public section
noncomputable section
namespace AbsoluteHodge.Polar
open OAI.NumberTheory.BirchSwinnertonDyer
open BSD Plate ExtQ Rzn TensorProduct Module Filter Sing
open scoped Topology

variable {R : Type} [CommRing R] (X : QP R) (b : R →+* Qbar) (p : ℕ)

variable (hp : X.Proj) (hd : X.Dim (2*p))

def middleDuality : Duality (weightZero X b p) := by
  let f := slicePair (X.pd hp (arch b) ℚ) (2*(p:ℤ)) (2*(p:ℤ))
  haveI : f.IsPerfPair := X.pd_slice_perfect hp hd (arch b) ℚ (by omega)
  let D := LinearEquiv.ofBijective f (LinearMap.IsPerfPair.bijective_left f)
  apply ofPair (nhds_le_seat b) D
  have h := (X.pair_pd_seat_slice hp hd b (2*(p:ℤ)) (2*(p:ℤ))).twist p p
  rw [twist_tate, show -((↑(2*p : ℕ)) : ℤ) + (p + (p:ℤ)) = 0 by omega, tate_zero] at h
  exact h

end AbsoluteHodge.Polar
