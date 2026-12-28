module
public import Polar.Middle
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.QP.Cup
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.InflateBij

/-! Pull back all degree-two classes and cup with a middle class.
The total target avoids any need to choose an inverse Lefschetz map. -/
@[expose] public section
noncomputable section
namespace AbsoluteHodge.Polar
open OAI.NumberTheory.BirchSwinnertonDyer
open BSD Plate ExtQ Rzn TensorProduct Module Filter Sing CategoryTheory
open scoped Topology

variable {R : Type} [CommRing R] {X Y : QP R} (i : X ⟶ Y) (b : R →+* Qbar) (p : ℕ)

def ambientCup :=
  (bCup (X.pt (arch b)) ℚ).overQ.compl₁₂
    ((bPull (i.pt (arch b)).hom.continuous ℚ).overQ ∘ₗ
      (Betti (Y.pt (arch b)) ℚ).sliceIn ℚ 2)
    ((Betti (X.pt (arch b)) ℚ).sliceIn ℚ (2*(p:ℤ)))

theorem ambientCup_pair :
    ((Y.realizeN b 2).twist 0).Pair (weightZero X b p)
      ((X.realize b).twist (0 + (p:ℤ))) (ambientCup i b p) (seat b) :=
  ((X.pair_seat_cup b).compl₁₂ ((i.hom_seat b).comp (Y.hom_sliceIn b 2))
    (X.hom_sliceIn b (2*(p:ℤ)))).twist 0 p

theorem ambientCup_complex (a : ℂ ⊗[ℚ] (Betti (Y.pt (arch b)) ℚ).slice 2)
    (x : ℂ ⊗[ℚ] (Betti (X.pt (arch b)) ℚ).slice (2*(p:ℤ))) :
    inflate (X.pt (arch b)) ℂ (ext₂ ℂ (ambientCup i b p) a x) =
      bCup _ ℂ (bPull (i.pt (arch b)).hom.continuous ℂ
        (inflateN (Y.pt (arch b)) ℂ 2 a).val)
        (inflateN (X.pt (arch b)) ℂ (2*(p:ℤ)) x).val := by
  let A := (bPull (i.pt (arch b)).hom.continuous ℚ).overQ ∘ₗ
    (Betti (Y.pt (arch b)) ℚ).sliceIn ℚ 2
  let B := (Betti (X.pt (arch b)) ℚ).sliceIn ℚ (2*(p:ℤ))
  have h := ext₂_nat (ambientCup i b p) (bCup (X.pt (arch b)) ℚ).overQ
    A B LinearMap.id (fun _ _ => rfl) a x
  rw [LinearMap.baseChange_id, LinearMap.id_apply] at h
  rw [h, inflate_bCup, coe_inflateN, coe_inflateN]
  dsimp only [A,B]
  rw [LinearMap.baseChange_comp, LinearMap.comp_apply, inflate_bPull]

end AbsoluteHodge.Polar
