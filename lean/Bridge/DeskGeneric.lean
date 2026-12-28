module
public import Bridge.GenericPass
public import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.Shrinking
public import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.FormalFlags.BranchRefinement

/-! Étale refinements of generically marked smooth models. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.Disk
open OAI.NumberTheory.Transcendence PeriodBounds.MarkedSystems PeriodBounds.ReturnBounds
open GeometricPeriods (Tin)
open scoped Cardinal

variable {K : IntermediateField ℚ ℂ}

theorem at_generic_point {A B : Type} [CommRing A] [CommRing B] [IsDomain A] [IsDomain B]
    [CharZero A] [Algebra A B] [Algebra A K] [Algebra B K] [IsScalarTower A B K]
    [Algebra.IsAlgebraic A K] (a : Function.Injective (algebraMap A K))
    (b : Function.Injective (algebraMap B K)) :
    Algebra.IsEtaleAt A (⊥ : Ideal B) := by
  unfold Algebra.IsEtaleAt Localization.AtPrime
  rw [Ideal.primeCompl_bot]
  change Algebra.FormallyEtale A (FractionRing B)
  have i : Function.Injective (algebraMap A (FractionRing B)) := by
    rw [IsScalarTower.algebraMap_eq A B]
    apply Function.Injective.comp (IsFractionRing.injective B _)
    rw [IsScalarTower.algebraMap_eq A B] at a
    exact Function.Injective.of_comp a
  let f : FractionRing B →+* K := IsFractionRing.lift b
  let := f.toAlgebra
  have : IsScalarTower B (FractionRing B) K :=
    IsScalarTower.of_algebraMap_eq fun x => (IsFractionRing.lift_algebraMap b x).symm
  have : IsScalarTower A (FractionRing B) K := by
    apply IsScalarTower.of_algebraMap_eq
    intro x
    rw [IsScalarTower.algebraMap_apply A B K,IsScalarTower.algebraMap_apply A B (FractionRing B),
        ← IsScalarTower.algebraMap_apply B (FractionRing B) K]
  have alg := Algebra.IsAlgebraic.tower_bot A (FractionRing B) K
  let g : FractionRing A →+* FractionRing B := IsFractionRing.lift i
  let := g.toAlgebra
  have : IsScalarTower A (FractionRing A) (FractionRing B) :=
    IsScalarTower.of_algebraMap_eq fun x => (IsFractionRing.lift_algebraMap i x).symm
  have : Algebra.IsAlgebraic (FractionRing A) (FractionRing B) :=
    ⟨fun x => (IsFractionRing.isAlgebraic_iff A _ _).mp (alg.1 x)⟩
  have : Algebra.FormallyEtale A (FractionRing A) :=
    Algebra.FormallyEtale.of_isLocalization (nonZeroDivisors A)
  have := Algebra.FormallyEtale.of_isSeparable (FractionRing A) (FractionRing B)
  exact Algebra.FormallyEtale.comp A (FractionRing A) _

end AbsoluteHodge.Bridge.Disk
