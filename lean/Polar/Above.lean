module
public import Polar.Projective
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.QP.Purity

/-! Degrees above twice the dimension have zero Betti cohomology.
There is no Hodge or contraction hypothesis in this range. -/

public section
namespace AbsoluteHodge.Polar
open OAI.NumberTheory.BirchSwinnertonDyer
open BSD Plate ExtQ Rzn Sing Filter
open scoped Topology

variable {R : Type} [CommRing R] (X : QP R) (b : R →+* Qbar) (p d : ℕ)

theorem above_zero (hp : X.Proj) (hd : X.Dim d) (hlt : d < p)
    (v : (Betti (X.pt (arch b)) ℚ).slice (2*(p:ℤ))) : v = 0 := by
  have h : 2*(d:ℤ) < 2*(p:ℤ) := by omega
  exact Subtype.ext (X.B_le_of_proj hp hd (arch b) ℚ h (DG.mem_slice.mp v.property))

theorem above_orbit (hp : X.Proj) (hd : X.Dim d) (hlt : d < p)
    (v : (Betti (X.pt (arch b)) ℚ).slice (2*(p:ℤ))) : geometricOrbitFinite X b p v := by
  apply to_gact X b p v
  apply finite_of_local (acts_weightZero X b p)
  rw [above_zero X b p d hp hd hlt v]
  exact Eventually.of_forall fun _ => by simp

end AbsoluteHodge.Polar
