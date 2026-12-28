module
public import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.Puiseux.InertiaCriterion
public import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.Puiseux.IntegralTest
import OAI.NumberTheory.Transcendence.Shared.UnramExt

/-! An unramified algebra over a disk has no local inertia. Values on the
punctured disk are integral power series and the constant term separates
lifts of the same base point. Apply the same argument to the normalized
cover, using that its localization recovers the given punctured cover. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.K1
open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems MarkedSystems.Puiseux
open LaurentSeries
open scoped PowerSeries

variable {A B : Type} [CommRing A] [CommRing B] (D : Tab A)

private lemma mer_fix (x : A →+* ℂ) (n : ℕ+) (a : D.L) :
    rescale (wheelRoot n) (D.mer x n a) = D.mer x n a := by
  apply (Series.send n).injective
  rw [← wheel_send]
  have expand : LaurentSeries.expand n (D.mer x 1 a) = D.mer x n a := by
    simpa using D.mer_expand x 1 n a
  rw [← expand,Series.send_base]
  exact wheel.commutes _

private lemma lift_invariant {R X : Type} [CommRing R] [CommRing X]
    [Algebra R X] [Module.Finite R X] [Algebra.Etale R X]
    (γ : R →+* ℂ⟦X⟧) (u : X →+* ℂ⸨X⸩)
    (comm : ∀ r, u (algebraMap R X r) = algebraMap ℂ⟦X⟧ ℂ⸨X⸩ (γ r))
    (ζ : ℂˣ) (fixed : ∀ r, rescale ζ (γ r : ℂ⸨X⸩) = (γ r : ℂ⸨X⸩))
    (a : X) : rescale ζ (u a) = u a := by
  let inc := algebraMap ℂ⟦X⟧ ℂ⸨X⸩
  have inj : Function.Injective inc := IsFractionRing.injective _ _
  have vals (a : X) : u a ∈ Set.range inc := by
    have hi : IsIntegral ℂ⟦X⟧ (u a) := by
      apply (IsIntegral.of_finite R a).map_of_comp_eq γ u
      exact RingHom.ext fun r => (comm r).symm
    exact IsIntegrallyClosed.isIntegral_iff.mp hi
  obtain ⟨v,hv⟩ := factor_of_range u inc inj vals
  let τ := PowerSeries.rescale (ζ : ℂ)
  have swap (f : ℂ⟦X⟧) : inc (τ f) = rescale ζ (inc f) := (rescale_coe ζ f).symm
  let := γ.toAlgebra
  let g : X →ₐ[R] ℂ⟦X⟧ := ⟨v, fun r => inj ((hv _).trans (comm r))⟩
  let f : X →ₐ[R] ℂ⟦X⟧ :=
    ⟨τ.comp v, fun r => inj (by
      change inc (τ (v (algebraMap R X r))) = inc (γ r)
      rw [swap,hv,comm]
      exact fixed r)⟩
  have eq : f = g := by
    apply Algebra.FormallyUnramified.ext_of_local PowerSeries.constantCoeff
    intro y
    change PowerSeries.constantCoeff (τ (v y)) = PowerSeries.constantCoeff (v y)
    rw [← PowerSeries.coeff_zero_eq_constantCoeff]
    simp [τ,PowerSeries.coeff_rescale]
  have h : τ (v a) = v a := DFunLike.congr_fun eq a
  rw [← hv a,← swap,h]

private lemma jet_fix (x : A →+* ℂ) (n : ℕ+) (r : D.R) :
    rescale (wheelRoot n) (D.jet x n r : ℂ⸨X⸩) = (D.jet x n r : ℂ⸨X⸩) := by
  have h := mer_fix D x n (algebraMap D.R D.L r)
  rwa [D.mer_R] at h

lemma mild_smooth [Algebra ℚ A] [Algebra.Smooth ℚ A] (f : B →+* D.R)
    (F : Type) [CommRing F] [Algebra B F] [Module.Finite B F] [Algebra.Etale B F] :
    D.Mild ((algebraMap D.R D.L).comp f) F 1 := by
  intro p hp
  obtain ⟨x,hx⟩ := Tab.generic p hp
  refine ⟨x,hx,?_⟩
  intro n u a
  rw [← Tab.wheelRoot_pow n (1 : ℕ+),show ((1 : ℕ+) : ℕ) = 1 from rfl,pow_one]
  exact lift_invariant ((D.jet x n).comp f) u.toRingHom
    (fun b => (u.commutes b).trans (D.mer_R x n (f b))) _
    (fun b => jet_fix D x n (f b)) a

set_option maxHeartbeats 720000 in
lemma mild_every [Algebra ℚ A] [Algebra.Smooth ℚ A] (f : B →+* D.L)
    (F : Type) [CommRing F] [Algebra B F] [Module.Finite B F] [Algebra.Etale B F]
    (h : D.Mild f F 1) (x : A →+* ℂ) : D.HasInertiaBoundAt f F x 1 := by
  intro n u a
  rw [← Tab.wheelRoot_pow n (1 : ℕ+),show ((1 : ℕ+) : ℕ) = 1 from rfl,pow_one]
  have healed := D.heal f F h
  let := healed.finite
  let := healed.etale
  let y := (D.pullSol f F (D.mer x n)).symm u
  let v := y.toRingHom.comp (algebraMap (D.Cap f F) (D.Pull f F))
  have fixed (b : D.Cap f F) : rescale (wheelRoot n) (v b) = v b := by
    apply lift_invariant (D.jet x n) v _ _ (jet_fix D x n) b
    intro r
    rw [RingHom.comp_apply,← IsScalarTower.algebraMap_apply,
      IsScalarTower.algebraMap_apply D.R D.L (D.Pull f F)]
    exact (y.commutes _).trans (D.mer_R ..)
  have eq : (rescale (wheelRoot n)).toRingHom.comp y.toRingHom = y.toRingHom :=
    IsLocalization.ringHom_ext (.powers (algebraMap D.R (D.Cap f F) D.w))
      (RingHom.ext fixed)
  have val := DFunLike.congr_fun eq (D.inc f F a)
  have id : y (D.inc f F a) = u a := DFunLike.congr_fun ((D.pullSol f F _).apply_symm_apply u) a
  rw [← id]
  exact val

end AbsoluteHodge.Bridge.K1
