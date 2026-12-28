module
public import Bridge.DyadicStrip
public import OAI.NumberTheory.Transcendence.Geo.Betti.RelativeCoeff

/-! A relative class on a neighborhood of the special fiber is determined
on that fiber by its value on the zero section. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.Affine.Pencil
open AlgebraicGeometry CategoryTheory Filter Topology Set
open OAI.NumberTheory.Transcendence Betti Disk
set_option maxHeartbeats 1700000

namespace Fiber
variable {A : Type} [CommRing A] (F : Fiber A)

structure Tube where
  U : Set (F.total.pt F.s)
  op : IsOpen U
  sub : F.special ⊆ U
  side : Set U
  edge : ∀ x : F.aside, (⟨x.val,sub (F.corner.inside x.property)⟩ : U) ∈ side

namespace Tube
variable {F} (T : Tube F)

def inc : C(F.aside,T.side) :=
  ⟨fun x => ⟨_,T.edge x⟩,((subIncl T.sub).continuous.comp
    (subIncl F.corner.inside).continuous).subtype_mk _⟩

def zero : C(F.X.pt F.s,T.U) := (subIncl T.sub).comp F.corner.point

def mark : C(F.bdry,T.side) := T.inc.comp F.corner.mark

variable (R : Type) [Ring R] (i : ℤ)

def read : subH R T.side i →ₗ[R] subH R F.bdry i :=
  relPullH R _ _ T.zero T.mark rfl i

def restrict : subH R T.side i →ₗ[R] relCohom R (subIncl F.corner.inside) i :=
  relPullH R _ _ (subIncl T.sub) T.inc rfl i

theorem read_restrict (y : subH R T.side i) :
    F.corner.read R i (T.restrict R i y) = T.read R i y := by
  exact relPullH_comp_apply R (subVal F.bdry) (subIncl F.corner.inside)
    F.corner.point F.corner.mark rfl (subVal T.side) (subIncl T.sub) T.inc rfl y

theorem read_central [AnRegular] {y : subH R T.side i} {x : subH R F.bdry i}
    (h : T.read R i y = x) :
    pullH R (subIncl T.sub) i (πH R (subVal T.side) i y) = F.central R i x := by
  have eq : T.restrict R i y = F.uncut R i x := by
    apply (F.corner_bijective R i).injective
    rw [T.read_restrict,h]
    exact ((LinearEquiv.ofBijective _ (F.corner_bijective R i)).apply_symm_apply x).symm
  change _ = πH R (subIncl F.corner.inside) i (F.uncut R i x)
  rw [← eq]
  exact (πH_relPullH R (subIncl F.corner.inside) (subVal T.side)
    (subIncl T.sub) T.inc rfl y).symm

end Tube

theorem extend_central [AnRegular] (i : ℤ) (x : subH ℚ F.bdry i) :
    extendH ℚ ℂ F.special i (F.central ℚ i x) =
      F.central ℂ i (relExtendH ℚ ℂ (subVal F.bdry) i x) := by
  have eq : relExtendH ℚ ℂ (subIncl F.corner.inside) i (F.uncut ℚ i x) =
      F.uncut ℂ i (relExtendH ℚ ℂ (subVal F.bdry) i x) := by
    apply (F.corner_bijective ℂ i).injective
    have h (R : Type) [Ring R] (v : subH R F.bdry i) : F.corner.read R i (F.uncut R i v) = v :=
      (LinearEquiv.ofBijective _ (F.corner_bijective R i)).apply_symm_apply _
    rw [h]
    exact (relExtendH_relPullH (subVal F.bdry) (subIncl F.corner.inside)
      F.corner.point F.corner.mark rfl ℂ (F.uncut ℚ i x)).symm.trans
      (congrArg (relExtendH ℚ ℂ (subVal F.bdry) i) (h ℚ x))
  simp only [central,LinearMap.comp_apply,LinearEquiv.coe_coe,← eq]
  exact postH_πH _ (Algebra.linearMap ℚ ℂ) _

#print axioms Tube.read_central
#print axioms extend_central
end Fiber
end AbsoluteHodge.Bridge.Affine.Pencil
