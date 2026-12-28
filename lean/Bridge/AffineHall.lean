module
public import Bridge.DefectAlgebraic
public import Bridge.RationalIsolation

/-! The marked base for a coordinate slice, including zero free coordinates. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.Disk
open OAI.NumberTheory.Transcendence PeriodBounds.MarkedSystems
open OAI.NumberTheory.BirchSwinnertonDyer BSD Common Plate
open scoped Common.Analytic TensorProduct
open MvPolynomial
variable {E : IntermediateField ℚ ℂ} [FiniteDimensional ℚ E]
    {σ : Type} [Fintype σ] (Q : MvPolynomial σ E) (x : σ → ℂ)
    (hx : IsUnit (eval₂Hom (algebraMap E ℂ) x Q))

open Algebra.TensorProduct in
omit [FiniteDimensional ℚ E] [Fintype σ] in
include hx in
theorem open_geometric (F : Type) [Field F] [Algebra E F] :
    IsDomain ((Localization.Away Q) ⊗[E] F) := by
  have : IsDomain (F ⊗[E] MvPolynomial σ E) :=
    (MvPolynomial.algebraTensorAlgEquiv E F).toMulEquiv.isDomain_iff.mpr inferInstance
  have hq : Q ≠ 0 := fun h => hx.ne_zero (by rw [h,map_zero])
  have hn : (1 : F) ⊗ₜ[E] Q ≠ 0 :=
    (map_ne_zero_iff includeRight (includeRight_injective (algebraMap E F).injective)).mpr hq
  refine (Algebra.TensorProduct.comm E _ F).toMulEquiv.isDomain_iff.mpr ?_
  refine (IsLocalization.Away.tensorProductEquivTMulRight E F Q (Localization.Away Q)
    ).toMulEquiv.isDomain_iff.mpr ?_
  exact IsLocalization.isDomain_of_le_nonZeroDivisors _
    (powers_le_nonZeroDivisors_of_noZeroDivisors hn)

@[implicit_reducible] def affineHall : Hall where
  E := E
  A := Localization.Away Q
  smooth := Algebra.Smooth.comp E (MvPolynomial σ E) _
  geometric := open_geometric Q x hx
  a :=
    ⟨IsLocalization.Away.lift Q hx, fun r => by
      rw [IsScalarTower.algebraMap_apply E (MvPolynomial σ E), IsLocalization.Away.lift_eq]
      exact eval₂_C ..⟩

omit [FiniteDimensional ℚ E] [Fintype σ] in
theorem affine_ext (a b : Sol (algebraMap E ℂ) (Localization.Away Q))
    (h : ∀ i : σ, a (algebraMap _ (Localization.Away Q) (X i : MvPolynomial σ E)) =
      b (algebraMap _ (Localization.Away Q) (X i : MvPolynomial σ E))) : a = b := by
  refine Sol.ext fun r => DFunLike.congr_fun (show a.toRingHom = b.toRingHom from ?_) r
  apply IsLocalization.ringHom_ext (Submonoid.powers Q)
  apply MvPolynomial.ringHom_ext
  · intro r
    have hc (u : Sol (algebraMap E ℂ) (Localization.Away Q)) :
        u (algebraMap (MvPolynomial σ E) (Localization.Away Q) (MvPolynomial.C r)) = algebraMap E ℂ r := by
      have hu : u (algebraMap E (Localization.Away Q) r) = algebraMap E ℂ r := u.commutes r
      rw [IsScalarTower.algebraMap_apply E (MvPolynomial σ E)] at hu
      exact hu
    exact (hc a).trans (hc b).symm
  · exact h

end AbsoluteHodge.Bridge.Disk

