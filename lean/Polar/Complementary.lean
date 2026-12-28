module
public import Polar.Cross
public import Polar.GeoOrbit
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Realize
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.QP.Purity

/-! Poincaré duality for complementary even degrees, twisted on both
sides so that the pairing takes values in the unit realization. -/

@[expose] public section
noncomputable section
namespace AbsoluteHodge.Polar
open OAI.NumberTheory.BirchSwinnertonDyer
open BSD Plate ExtQ Rzn TensorProduct Module Filter Sing
open scoped Topology

variable {R : Type} [CommRing R] (X : QP R) (b : R →+* Qbar) (p q : ℕ)
  (hp : X.Proj) (hd : X.Dim (p+q))

def complementary := slicePair (X.pd hp (arch b) ℚ) (2*(p:ℤ)) (2*(q:ℤ))

include hd in
theorem complementary_perfect : (complementary X b p q hp).IsPerfPair :=
  X.pd_slice_perfect hp hd (arch b) ℚ (by omega)

include hd in
theorem complementary_pair :
    (weightZero X b p).Pair (weightZero X b q) Rzn.unit (complementary X b p q hp) (seat b) := by
  have h := (X.pair_pd_seat_slice hp hd b (2*(p:ℤ)) (2*(q:ℤ))).twist p q
  rw [twist_tate, show -((↑(p+q : ℕ)) : ℤ) + (p + (q:ℤ)) = 0 by omega, tate_zero] at h
  exact h

theorem extendedCross_complementary
    (x : ℂ ⊗[ℚ] (Betti (X.pt (arch b)) ℚ).slice (2*(p:ℤ)))
    (y : ℂ ⊗[ℚ] (Betti (X.pt (arch b)) ℚ).slice (2*(q:ℤ))) :
    extendedCross ℂ (complementary X b p q hp) x y =
      X.pd hp (arch b) ℂ (inflateN (X.pt (arch b)) ℂ (2*(p:ℤ)) x).val
        (inflateN (X.pt (arch b)) ℂ (2*(q:ℤ)) y).val := by
  induction x using induction_emb with
  | add => simp [*]
  | smul => simp [*]
  | emb u =>
    induction y using induction_emb with
    | add => simp [*]
    | smul => simp [*]
    | emb v =>
      rw [extendedCross_apply, ext₂_emb, aug_emb, inflateN_emb, inflateN_emb]
      exact (X.pd_coeff hp (arch b) (algebraMap ℚ ℂ) u.val v.val).symm

end AbsoluteHodge.Polar
