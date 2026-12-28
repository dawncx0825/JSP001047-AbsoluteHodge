module
public import Bridge.DeskGeneric

/-! Shrink the source of a pointed map until its transition is étale. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.Disk
open OAI.NumberTheory.Transcendence PeriodBounds.MarkedSystems PeriodBounds.ReturnBounds
open GeometricPeriods (Tin)
open scoped Cardinal

variable {K : IntermediateField ℚ ℂ}

theorem finite_rat (D : Hall) : Algebra.FiniteType ℚ D.A :=
  Algebra.FiniteType.trans (S := D.E) inferInstance inferInstance

theorem etale_refine [Tin] {D E : Desk K} (f : Pass E D) (h : f.Pointed) :
    ∃ L : Desk K, E ≤ L ∧ D ≤ L := by
  let := f.ψ.toAlgebra
  let := D.val.toAlgebra
  let := E.val.toAlgebra
  have : IsScalarTower D.A E.A K := by
    refine IsScalarTower.of_algebraMap_eq fun x => ?_
    change D.val x = E.val (f.ψ x)
    apply Subtype.ext
    rw [E.eq,D.eq,← Hom.pt_apply,h.anchored]
  have : IsScalarTower ℚ D.A E.A := by infer_instance
  have := finite_rat E
  have := Algebra.FiniteType.of_restrictScalars_finiteType ℚ D.A E.A
  have := Algebra.FiniteType.isNoetherianRing D.E D.A
  have := Algebra.FinitePresentation.of_finiteType.mp
    (inferInstance : Algebra.FiniteType D.A E.A)
  have : CharZero D.A := charZero_of_injective_algebraMap (algebraMap ℚ D.A).injective
  have := D.algebraic
  have := at_generic_point (K := K) (A := D.A) (B := E.A) D.inj E.inj
  obtain ⟨r,hr,et⟩ := Algebra.exists_etale_of_isEtaleAt (R := D.A) (⊥ : Ideal E.A)
  obtain ⟨L,j,m⟩ := E.inlet (r := r) hr
  let g := Desk.arrow j
  refine ⟨L,j,f.comp g,h.comp (Desk.pointed j),?_⟩
  let := g.ψ.toAlgebra
  have := m.away
  let e := IsLocalization.algEquiv (Submonoid.powers r) (Localization.Away r) L.A
  have eq : (f.comp g).ψ = e.toRingEquiv.toRingHom.comp (algebraMap D.A (Localization.Away r)) := by
    ext x
    rw [RingHom.comp_apply,IsScalarTower.algebraMap_apply D.A E.A]
    exact (e.commutes (f.ψ x)).symm
  rw [eq]
  exact RingHom.Etale.stableUnderComposition _ _ (RingHom.etale_algebraMap.mpr et)
    (RingHom.Etale.of_bijective e.bijective)

end AbsoluteHodge.Bridge.Disk
