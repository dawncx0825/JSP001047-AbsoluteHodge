module
public import Bridge.ReadingExplicit
public import Bridge.PathOrigin
public import Bridge.DyadicFinal
/-! The complex coefficient map and the actual specialization matrix. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.Affine.Pencil
open AlgebraicGeometry CategoryTheory Filter Set Topology Matrix Module
open OAI.NumberTheory.Transcendence Betti IteratedPeriods Analytic Geo Cell
open PeriodBounds PeriodBounds.MarkedSystems PeriodBounds.GeometricFamilies
open Disk Disk.Shore Disk.Shore.Compact Groups
set_option maxHeartbeats 2200000
set_option synthInstance.maxSize 4096
attribute [local instance] AnRegular.assembled Poincare.assembled
section
variable {W : Hall} {Y : SchFT W.A} {i : ℤ} {J : Type} [Fintype J] [DecidableEq J]
    (m : Marking W J (single Y) i) (x : W.Mark)

def readComplex : (J × Unit → ℂ) →ₗ[ℂ] cohom ℂ (Y.pt (W.seat (W.loc x))) i :=
  (singleB (W.seat (W.loc x)) ℂ i Y).toLinearMap.comp ((betti (m.b x)).comp atUnit)

theorem read_rat (v : J → ℚ) :
    readComplex m x (fun j => (v j.1 : ℂ)) =
      extendH ℚ ℂ _ i (readFiber m x v) := by
  have h : (m.b x).equivFun.symm v = ∑ j, v j • m.b x j :=
    (m.b x).equivFun_symm_apply v
  simp only [readComplex,LinearMap.comp_apply,LinearEquiv.coe_coe,betti,
    Fintype.linearCombination_apply,map_sum,map_smul,singleB_castB,readFiber,
    LinearEquiv.trans_apply,h]
  refine Finset.sum_congr rfl fun j _ => ?_
  exact (Rat.cast_smul_eq_qsmul ℂ (v j) _)

theorem read_product {I : Type} [Fintype I] (D : Matrix (J × Unit) (I × Unit) ℚ)
    (v : I → J → ℚ) (h : ∀ j k, D (k,()) (j,()) = v j k)
    (c : I × Unit → ℂ) :
    readComplex m x ((D.map (algebraMap ℚ ℂ)) *ᵥ c) =
      ∑ j, atUnit c j • extendH ℚ ℂ _ i (readFiber m x (v j)) := by
  have e : (D.map (algebraMap ℚ ℂ)) *ᵥ c =
      ∑ j, atUnit c j • (fun k : J × Unit => (v j k.1 : ℂ)) := by
    ext ⟨k,⟨⟩⟩
    simp only [mulVec,dotProduct,Fintype.sum_prod_type,Fintype.sum_unique,
      Matrix.map_apply,h,Pi.smul_apply,Finset.sum_apply,smul_eq_mul]
    exact Finset.sum_congr rfl fun j _ => mul_comm _ _
  rw [e]
  simp only [map_sum,map_smul,read_rat]
end

namespace PencilModel
open RankTest.Tate
variable {W : Hall} {M : AffineCompactification W.A} {a : ℕ} (A : PencilModel W M a)
    {I : Type} [Fintype I] [DecidableEq I] (b : Marking W I (Cell.single M.U) M.d)
    (sp : Before (i := (M.d:ℤ)) A)

theorem origin_entry (j : I) (k : Fin A.Q.rank) :
    specialized M b rfl sp (k,()) (j,()) = A.origin b sp j k := by
  rw [A.special_entry]
  have h : (fun t : I => (Pi.single (j,()) 1 : I × Unit → ℚ) (t,())) = Pi.single j 1 := by
    ext t
    simp [Pi.single_apply]
  unfold centerVector
  rw [h]
  rfl

#print axioms read_rat
#print axioms read_product
#print axioms origin_entry
end PencilModel
end AbsoluteHodge.Bridge.Affine.Pencil
