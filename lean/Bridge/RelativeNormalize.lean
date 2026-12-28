module
public import Bridge.RelativeNormalizer
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.Affine.Pencil
open AlgebraicGeometry CategoryTheory Limits Filter Set
open OAI.NumberTheory.Transcendence IteratedPeriods
open Scheme.Hom LineBundle Scheme.IdealSheafData
set_option maxHeartbeats 2000000

open PeriodBounds.MarkedSystems Polynomial Disk Disk.Arc MumfordTate.M Curves
variable {R : Type} [CommRing R] [Algebra ℚ R] {ι : Type} [Fintype ι]
def interpolant (a b d : R) (u : R[X]) : R[X] :=
  C a + X*C b + X^2 * (C (d-a-b) + (X-1)*u)

theorem normalize_top (a b d : R) (p q : ℚ[X]) (k : ℕ) {r t : ℚ[X]}
    (eq : r * scaled k q = 1 + X^2 * (X-1)*t) :
    ∃ u : R[X], interpolant a b d u = r.map (algebraMap ℚ R) * topPoly a b d k p q := by
  let f := algebraMap ℚ R
  let Q := (scaled k q).map f
  let P := (scaled k p).map f
  let L := r.map f
  let T := t.map f
  let B := C a + X*C b + X^2*C (d-a-b)
  let U := C (f (1/4)) * (P - C (a+2*b)*Q) - C (d-a-b)*Q
  have e : L*Q = 1 + X^2*(X-1)*T := by
    unfold L Q T
    rw [← Polynomial.map_mul,eq,Polynomial.map_add,Polynomial.map_mul,Polynomial.map_mul,
      Polynomial.map_pow,Polynomial.map_sub,map_X,Polynomial.map_one]
  have split : topPoly a b d k p q = Q*B + X^2*(X-1)*U := by
    unfold topPoly B U Q P f
    ring
  refine ⟨T*B+L*U,?_⟩
  change _ = L * _
  rw [split,_root_.mul_add L (Q*B),← mul_assoc L Q B,e]
  unfold interpolant B
  ring

#print axioms normalize_top
end AbsoluteHodge.Bridge.Affine.Pencil
