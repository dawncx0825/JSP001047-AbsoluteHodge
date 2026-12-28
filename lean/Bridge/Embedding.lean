module
public import Polar.Uniform

/-! A complex embedding of any algebraic extension of the rationals
gives an algebraic point of the Plate construction. -/
@[expose] public section
noncomputable section
namespace AbsoluteHodge.Bridge
open OAI.NumberTheory.BirchSwinnertonDyer
open BSD Plate ExtQ Rzn Module Filter Sing
open scoped Topology

variable {K : Type} [Field K] [Algebra ℚ K] [Algebra.IsAlgebraic ℚ K]

def point (i : K →ₐ[ℚ] ℂ) : K →ₐ[ℚ] Qbar :=
  qbarAlg.symm.toAlgHom.comp
    (i.codRestrict alg.toSubalgebra (fun x =>
      mem_alg.mpr ((Algebra.IsAlgebraic.isAlgebraic (R := ℚ) x).algHom i)))

theorem arch_point (i : K →ₐ[ℚ] ℂ) : arch (point i).toRingHom = i.toRingHom := by
  ext x
  exact congrArg Subtype.val (qbarAlg.apply_symm_apply
    (⟨i x, mem_alg.mpr ((Algebra.IsAlgebraic.isAlgebraic (R := ℚ) x).algHom i)⟩ : alg))

theorem point_injective : Function.Injective (point (K := K)) := by
  intro i j he
  have e := (arch_point i).symm.trans ((congrArg (fun f : K →ₐ[ℚ] Qbar =>
    arch f.toRingHom) he).trans (arch_point j))
  ext x
  exact DFunLike.congr_fun e x

end AbsoluteHodge.Bridge
