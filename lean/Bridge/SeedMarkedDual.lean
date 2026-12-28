module
public import Bridge.SeedOpenPair
public import Bridge.SeedFramedMark
public import Bridge.RationalMeasurement
import OAI.NumberTheory.Transcendence.PeriodBounds.GeometricFamilies.VariationProofs

/-! Use Poincaré dual coordinates for the specified marking. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.Affine
open AlgebraicGeometry CategoryTheory Limits Filter
open OAI.NumberTheory.Transcendence Spread Spread.Tower IteratedPeriods
set_option maxHeartbeats 2200000
namespace Pencil
open PeriodBounds MarkedSystems GeometricFamilies Cell Betti
attribute [local instance] AnRegular.assembled Poincare.assembled
variable {W : Hall} {I : Type} {i : ℤ}
    (M : AffineCompactification W.A) (b : Marking W I (single M.U) i)
    (e : i = (M.d : ℤ)) (t : W.Mark)

abbrev overMark : Fiber W.A where
  M := M
  s := W.seat (W.loc t)
  u := Sp.map ((algebraMap W.E W.A).comp (algebraMap ℚ W.E))

local notation "F" => overMark M t

def classes : Module.Basis I ℚ (cohom ℚ (M.U.pt (F).s) i) :=
  (b.b t).map (singleB (F).s ℚ i M.U)

def coordinates : (I → ℚ) ≃ₗ[ℚ] subH ℚ (F).bdry i :=
  ((classes M b t).constr ℚ).trans ((F).middle_dual ℚ e).symm

theorem read_coordinate (v : I → ℚ) (j : I) :
    ((F).middle_dual ℚ e (coordinates M b e t v)) (classes M b t j) = v j := by
  exact (congrArg (fun l => l (classes M b t j))
    (((F).middle_dual ℚ e).apply_symm_apply ((classes M b t).constr ℚ v))).trans
    ((classes M b t).constr_basis ℚ v j)

def columns : (I → ℚ) →ₗ[ℚ] cohom ℚ (F).special i :=
  (F).central ℚ i ∘ₗ (coordinates M b e t).toLinearMap

theorem columns_injective : Function.Injective (columns M b e t) :=
  (F).injective_central.comp (coordinates M b e t).injective

theorem columns_mod_ambient {x : I → ℚ} {w : cohom ℚ ((F).total.pt (F).s) i}
    (h : columns M b e t x = pullH ℚ (subVal (F).special) i w) : x = 0 :=
  (coordinates M b e t).injective (((F).no_ambient h).trans (map_zero _).symm)

#print axioms read_coordinate
#print axioms columns_injective
#print axioms columns_mod_ambient
end Pencil
end AbsoluteHodge.Bridge.Affine
