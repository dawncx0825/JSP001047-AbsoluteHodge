module
public import Bridge.DeskEtale

/-! A smooth model inside the specified field for any finite set of coordinates. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.Disk
open OAI.NumberTheory.Transcendence PeriodBounds.MarkedSystems PeriodBounds.ReturnBounds
open GeometricPeriods (Tin)
open scoped Cardinal

variable {K : IntermediateField ℚ ℂ}

structure Model (K : IntermediateField ℚ ℂ) extends Hall where
  val : A →+* K
  inj : Function.Injective val
  eq (r) : (val r : ℂ) = a r

namespace Model

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 540000 in
theorem exists_model {E : IntermediateField ℚ ℂ} [FiniteDimensional ℚ E] (le : E ≤ K)
    {T : Set ℂ} (fin : T.Finite) (sub : T ⊆ K) :
    ∃ M : Model K, E ≤ M.E ∧ T ⊆ Set.range M.a := by
  let := (IntermediateField.inclusion le).toAlgebra
  let U : Set K := Subtype.val ⁻¹' T
  have fg : (Algebra.adjoin E U).FG :=
    ⟨(fin.preimage Subtype.val_injective.injOn).toFinset,by rw [Set.Finite.coe_toFinset]⟩
  obtain ⟨S,_,_,_,_,j,hj,hr⟩ := smooth_ring _ fg
  let c : K →ₐ[E] ℂ := { K.val.toRingHom with commutes' := fun _ => rfl }
  obtain ⟨L,il,_,fd,sm,geo,_,hc⟩ := Rocks.of_prerequisites.polish (c.comp j)
  let _ : Algebra ℚ S := Algebra.compHom S (algebraMap ℚ E)
  let H : Hall := { E := L, A := S, geometric := geo, a := ⟨(c.comp j).toRingHom,hc⟩ }
  refine ⟨⟨H,j.toRingHom,hj,fun _ => rfl⟩,il,?_⟩
  intro x hx
  let y : K := ⟨x,sub hx⟩
  obtain ⟨r,er⟩ := hr y (Algebra.subset_adjoin (show y ∈ U from hx))
  exact ⟨r,congrArg c er⟩

end Model
end AbsoluteHodge.Bridge.Disk
