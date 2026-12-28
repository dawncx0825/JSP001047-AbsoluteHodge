module
public import Mathlib.RingTheory.Etale.QuasiFinite
public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import Mathlib.RingTheory.Localization.FractionRing

/-! A generically algebraic étale algebra becomes finite over a basic
open of the base. One denominator clears all the algebra generators. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge

variable (B S : Type) [CommRing B] [IsDomain B] [CommRing S] [Algebra B S]
  [Algebra.IsAlgebraic B S] [Algebra.Etale B S]

private lemma cancel_integral {A R : Type} [CommRing A] [CommRing R] [Algebra A R]
    {a : A} {x : R} (ha : IsUnit a) (hx : IsIntegral A (algebraMap A R a * x)) :
    IsIntegral A x := by
  obtain ⟨b,hb⟩ := ha.exists_left_inv
  have h := (isIntegral_algebraMap (A := R) (x := b)).mul hx
  rwa [← mul_assoc, ← map_mul, hb, map_one, one_mul] at h

theorem curve_away :
    ∃ f : B, f ≠ 0 ∧ (Localization.awayMap (algebraMap B S) f).Finite ∧
      (Localization.awayMap (algebraMap B S) f).Etale := by
  classical
  obtain ⟨s,hs⟩ := Algebra.FiniteType.out (R := B) (A := S)
  choose c hc hi using fun x : S => (Algebra.IsAlgebraic.isAlgebraic (R := B) x).exists_integral_multiple
  let f := ∏ x ∈ s, c x
  let A := Localization.Away f
  let R := Localization.Away (algebraMap B S f)
  let v := Localization.awayMap (algebraMap B S) f
  have hv : v.Etale := RingHom.Etale.isStableUnderBaseChange.localizationPreserves.away
    _ f A R (RingHom.etale_algebraMap.mpr inferInstance)
  refine ⟨f,Finset.prod_ne_zero_iff.mpr (fun x _ => hc x),?_,hv⟩
  let : Algebra A R := v.toAlgebra
  have h (x : B) : algebraMap A R (algebraMap B A x) = algebraMap S R (algebraMap B S x) := by
    change v _ = _
    unfold v Localization.awayMap IsLocalization.Away.map
    rw [IsLocalization.map_eq]
  have : IsScalarTower B A R := .of_algebraMap_eq fun x =>
    (IsScalarTower.algebraMap_apply B S R x).trans (h x).symm
  have : Algebra.Etale A R := RingHom.etale_algebraMap.mp hv
  have hu : IsUnit (algebraMap B A f) := IsLocalization.Away.algebraMap_isUnit _
  have gen (x : S) (hx : x ∈ s) : IsIntegral A (algebraMap S R x) := by
    have hd : IsUnit (algebraMap B A (c x)) :=
      isUnit_of_dvd_unit (map_dvd _ (Finset.dvd_prod_of_mem c hx)) hu
    apply cancel_integral hd
    rw [h, ← map_mul, ← Algebra.smul_def]
    exact (hi x).algebraMap.tower_top
  have all (x : S) : IsIntegral A (algebraMap S R x) := by
    have hx : x ∈ Algebra.adjoin B (s : Set S) := by rw [hs]; trivial
    induction hx using Algebra.adjoin_induction with
    | mem y hy => exact gen y hy
    | algebraMap b => rw [← h]; exact isIntegral_algebraMap
    | add _ _ _ _ h₁ h₂ => rw [map_add]; exact h₁.add h₂
    | mul _ _ _ _ h₁ h₂ => rw [map_mul]; exact h₁.mul h₂
  have : Algebra.IsIntegral A R := by
    constructor
    intro x
    obtain ⟨n,y,hy⟩ := IsLocalization.Away.surj (algebraMap B S f) x
    apply cancel_integral (hu.pow n)
    rw [map_pow,h,mul_comm,hy]
    exact all y
  exact RingHom.finite_algebraMap.mpr Algebra.IsIntegral.finite

end AbsoluteHodge.Bridge
