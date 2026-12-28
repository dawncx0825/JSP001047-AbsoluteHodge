module
public import Bridge.TateOrthogonal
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

omit [DecidableEq I] [DecidableEq J] in
theorem expand_pair {V U : Type} [AddCommGroup V] [Module ℂ V]
    [AddCommGroup U] [Module ℂ U] (L : V →ₗ[ℂ] U →ₗ[ℂ] ℂ)
    (X : I → V) (Y : J → U) (B : Matrix I J ℚ)
    (h : ∀ a b, L (X a) (Y b) = algebraMap ℚ ℂ (B a b))
    (x : I → ℂ) (y : J → ℂ) :
    (B.map (algebraMap ℚ ℂ) *ᵥ y) ⬝ᵥ x =
      L (∑ a, x a • X a) (∑ b, y b • Y b) := by
  rw [map_sum L,LinearMap.sum_apply]
  refine Finset.sum_congr rfl ?_
  intro a _
  rw [map_smul,LinearMap.smul_apply,smul_eq_mul,mul_comm, map_sum]
  apply congrArg (fun z => x a * z)
  refine Finset.sum_congr rfl ?_
  intro b _
  rw [map_smul,smul_eq_mul,h,mul_comm]
  rfl

theorem gram_dot {d : ℕ} (dim : (Z).Dim d)
    (h : m.DefinesRail A) (u : n.DefinesRail M)
    {a b : ℤ} (big : (d:ℤ) < a+b)
    (x : I → ℂ) (hx : x ∈ (A.fiber s).F a)
    (y : J → ℂ) (hy : y ∈ (M.fiber s).F b) :
    ((gramAt s hs hp m n).map (algebraMap ℚ ℂ) *ᵥ y) ⬝ᵥ x = 0 := by
  let r := (W.loc s).toRingHom
  let p := asQP_proj S hs hp
  let L := slicePair ((Z).pd p r ℂ) i j
  have e : L (vecAt hs hp m s x) (vecAt hs hp n s y) = 0 :=
    pd_zero hs hp m n s dim h u big x hx y hy
  rw [vecAt_sum,vecAt_sum] at e
  have ent (l : I) (k : J) : L
      ((Sing.bCoeff _ (algebraMap ℚ ℂ).toAddMonoidHom).slice i (basisAt hs hp m s l))
      ((Sing.bCoeff _ (algebraMap ℚ ℂ).toAddMonoidHom).slice j (basisAt hs hp n s k)) =
      algebraMap ℚ ℂ (gramAt s hs hp m n l k) :=
    (Z).pd_coeff p r (algebraMap ℚ ℂ) (basisAt hs hp m s l).val (basisAt hs hp n s k).val
  exact (expand_pair L _ _ _ ent x y).trans e

#print axioms gram_dot
end AbsoluteHodge.Bridge.RankTest.Tate
