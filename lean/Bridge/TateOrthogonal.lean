module
public import Bridge.TateFiltration
public import Bridge.OrbitRealFiber
public import Bridge.BasisTwist
public import Bridge.OrbitRealPure
public import Bridge.RationalMeasurement
import OAI.NumberTheory.Transcendence.Geo.Along.Betti
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.LefschetzHodge

@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.RankTest.Tate
open AlgebraicGeometry CategoryTheory TopologicalSpace Matrix Module
open OAI.NumberTheory.BirchSwinnertonDyer BSD Common Plate
open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems GeometricFamilies Groups
open scoped Common.Analytic
open Disk
set_option maxHeartbeats 3000000
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 300000

variable {W : Hall} {S : SchFT W.A} (hs : Smooth S.π) (hp : IsProjective S.π)
    {i j : ℤ} {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    (m : Marking W I (Cell.single S) i) (n : Marking W J (Cell.single S) j)
    {A : HodgeSystem 2 W I} {M : HodgeSystem 2 W J}
    (s : W.Mark)
local notation "Z" => asQP S hs hp

def vecAt (x : I → ℂ) : ((Z).B (W.loc s).toRingHom ℂ).slice i :=
  (cellBetti S hs hp (W.loc s).toRingHom ℂ i).symm (betti (m.b s) x)

omit [DecidableEq I] in
theorem vecAt_sum (x : I → ℂ) :
    vecAt hs hp m s x =
      ∑ l, x l • (Sing.bCoeff _ (algebraMap ℚ ℂ).toAddMonoidHom).slice i
        (basisAt hs hp m s l) := by
  apply (cellBetti S hs hp (W.loc s).toRingHom ℂ i).injective
  erw [vecAt,LinearEquiv.apply_symm_apply,betti,Fintype.linearCombination_apply,map_sum]
  refine Finset.sum_congr rfl ?_
  intro l _
  erw [map_smul,cellBetti_coeff]
  erw [basisAt,Basis.map_apply,LinearEquiv.apply_symm_apply]
  rfl

theorem pd_zero {d : ℕ} (dim : (Z).Dim d)
    (h : m.DefinesRail A) (u : n.DefinesRail M)
    {a b : ℤ} (big : (d:ℤ) < a+b)
    (x : I → ℂ) (hx : x ∈ (A.fiber s).F a)
    (y : J → ℂ) (hy : y ∈ (M.fiber s).F b) :
    (Z).pd (asQP_proj S hs hp) (W.loc s).toRingHom ℂ
      (vecAt hs hp m s x).val (vecAt hs hp n s y).val = 0 := by
  have ex := read_hodge S hs hp (W.loc s).toRingHom i (m.b s) (h.mhs s) a x hx
  have ey := read_hodge S hs hp (W.loc s).toRingHom j (n.b s) (u.mhs s) b y hy
  have z := ((Z).product_pd (asQP_proj S hs hp) dim (W.loc s).toRingHom).cup.f a b _ ex _ ey
  change _ ∈ (if a+b ≤ -(-(d:ℤ)) then (⊤ : Submodule ℂ ℂ) else ⊥) at z
  rw [neg_neg,ite_eq_right (not_le_of_gt big),Submodule.mem_bot] at z
  exact z

#print axioms pd_zero
end AbsoluteHodge.Bridge.RankTest.Tate
