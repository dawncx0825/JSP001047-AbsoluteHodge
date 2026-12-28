module
public import Bridge.RelativeProgram
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.Affine.Pencil
open AlgebraicGeometry CategoryTheory Limits Filter Set
open OAI.NumberTheory.Transcendence IteratedPeriods
open Scheme.Hom LineBundle Scheme.IdealSheafData
set_option maxHeartbeats 2000000

open PeriodBounds.MarkedSystems Polynomial Disk Disk.Arc MumfordTate.M Curves
variable {R : Type} [CommRing R] [Algebra ℚ R] {ι : Type} [Fintype ι]

def linearSection (Y : SchFT R) (d : Option ι → Y.X.Raw) (A : Data ι R) :=
  ∑ i, Y.π.spCoord (component A i) * d i

def varying (Y : SchFT R) (d : Option ι → Y.X.Raw) (u : Option ι → R[X]) :=
  ∑ i, (family Y).π.spCoord (u i) * (projY Y).rawMap (d i)

omit [Algebra ℚ R] in
theorem varying_reg (Y : SchFT R) {L : Y.X.Line} {d : Option ι → Y.X.Raw}
    (reg : ∀ i, L.Reg (d i)) (u : Option ι → R[X]) :
    ((projY Y).lineMap L).Reg (varying Y d u) :=
  (family Y).π.reg_sum_spCoord (fun i => (reg i).pull (projY Y)) u

omit [Algebra ℚ R] in
theorem varying_coeff (Y : SchFT R) (d : Option ι → Y.X.Raw)
    (A B D : Data ι R) (u : Option ι → R[X]) :
    equation Y (linearSection Y d A) (linearSection Y d B) (linearSection Y d D) (varying Y d u) =
      varying Y d (coeff A B D u) := by
  have e (c : R) : (projY Y).rawMap (Y.π.spCoord c) = (family Y).π.spCoord (C c) := by
    rw [← comp_spCoord,show projY Y ≫ Y.π = (family Y).π ≫ Sp.map C from
      (Y.cart (Sp.map C)).pb.w,spCoord_comp_map]
  simp only [equation,arc,linearSection,varying,map_sub,map_sum,map_mul,e,
    Finset.mul_sum,← Finset.sum_sub_distrib,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  simp only [coeff,interpolant,map_add,map_mul,map_sub,map_pow,map_one,time]
  ring

#print axioms varying_reg
#print axioms varying_coeff
end AbsoluteHodge.Bridge.Affine.Pencil
