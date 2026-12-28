module
public import Bridge.RelativeModel
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.Affine.Pencil
open AlgebraicGeometry CategoryTheory Limits Filter Set
open OAI.NumberTheory.Transcendence IteratedPeriods
open Scheme.Hom LineBundle Scheme.IdealSheafData
set_option maxHeartbeats 2000000

open PeriodBounds PeriodBounds.MarkedSystems PeriodBounds.GeometricFamilies Puiseux
open Groups Matrix RankTest.Tate Betti Disk Disk.Shore
attribute [local instance] AnRegular.assembled Poincare.assembled
variable {W : Hall} {M : AffineCompactification W.A} {a : ℕ}
    {I : Type} [Fintype I] [DecidableEq I] {i : ℤ}
    (b : Marking W I (Cell.single M.U) i) (e : i = (M.d : ℤ))
    (A : PencilModel W M a)
local notation "S₀" => overMark M W.zero
local notation "V₀" => A.Q.R.tensor (HodgeSystem.tate 2 A.Q.C.W a)
local notation "U₀" => Fin A.Q.rank × Unit

abbrev Before := cohom ℚ (S₀).special i →ₗ[ℚ] (U₀ → ℚ)

variable (sp : Before (i := i) A)

def projectSpecial := A.B.out.β.mulVecLin ∘ₗ sp

theorem special_kernel (inj : Function.Injective sp)
    (lifts : ∀ v, Restricted A.Q.arrow A.Q.m A.Q.C.W.zero v →
      ∃ w, sp (pullH ℚ (subVal (S₀).special) i w) = v) :
    LinearMap.ker (projectSpecial A sp) ≤ LinearMap.range (pullH ℚ (subVal (S₀).special) i) := by
  intro x hx
  obtain ⟨w,hw⟩ := lifts (sp x) ((A.B.ker _ _).mp hx)
  exact ⟨w,inj hw⟩

theorem special_product :
    specialized M b e (projectSpecial A sp) = A.B.out.β * specialized M b e sp := by
  apply Matrix.ext_of_mulVec_single
  intro k
  unfold specialized
  rw [← mulVec_mulVec,LinearMap.toMatrix'_mulVec,LinearMap.toMatrix'_mulVec]
  rfl

theorem special_fixed (fix : ∀ v, (A.Q.T.mon (V₀).toArithmeticSystem).val *ᵥ sp v = sp v) :
    (A.Q.T.mon A.B.V.toArithmeticSystem).val * specialized M b e (projectSpecial A sp) =
      specialized M b e (projectSpecial A sp) := by
  rw [special_product,← Matrix.mul_assoc,← A.Q.T.mon_step A.B.out,Matrix.mul_assoc]
  congr 1
  apply Matrix.ext_of_mulVec_single
  intro k
  unfold specialized
  rw [← mulVec_mulVec,LinearMap.toMatrix'_mulVec]
  exact fix _

#print axioms special_kernel
#print axioms special_product
#print axioms special_fixed
end AbsoluteHodge.Bridge.Affine.Pencil
