module
public import Bridge.PolarGuard
/-! Integral bases for a geometric kernel. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.Disk
open Matrix Module OAI.NumberTheory.Transcendence Groups PeriodBounds.MarkedSystems
variable {I J K : Type} [DecidableEq I] [Fintype I] [DecidableEq J] [Fintype J]
  [DecidableEq K] [Fintype K]

set_option maxHeartbeats 600000

omit [DecidableEq J] [Fintype J] in
theorem kernel_split (A : (I → ℤ) →ₗ[ℤ] (J → ℚ)) :
    ∃ (n : ℕ) (i : Matrix I (Fin n) ℤ) (l : Matrix (Fin n) I ℤ),
      l * i = 1 ∧ (∀ x, A (i *ᵥ x) = 0) ∧ ∀ x, A x = 0 → i *ᵥ (l *ᵥ x) = x := by
  obtain ⟨s,hs⟩ := LinearMap.exists_rightInverse_of_surjective A.rangeRestrict
    (LinearMap.range_eq_top.mpr (by
      rintro ⟨y,x,rfl⟩
      exact ⟨x,rfl⟩))
  let p := LinearMap.id - (s.comp A.rangeRestrict)
  have h (x) : p x ∈ LinearMap.ker A := by
    have e := LinearMap.congr_fun hs (A.rangeRestrict x)
    change A (x - s (A.rangeRestrict x)) = 0
    rw [map_sub,show A (s (A.rangeRestrict x)) = A x from congrArg Subtype.val e,sub_self]
  let f := p.codRestrict (LinearMap.ker A) h
  have fp (x) (hx : A x = 0) : (f x).val = x := by
    change x - s (A.rangeRestrict x) = x
    rw [show A.rangeRestrict x = 0 from Subtype.ext hx,map_zero,sub_zero]
  let b := (Module.finBasis ℤ (LinearMap.ker A)).equivFun
  let inj := (LinearMap.ker A).subtype.comp b.symm.toLinearMap
  let proj := b.toLinearMap.comp f
  refine ⟨_,LinearMap.toMatrix' inj,LinearMap.toMatrix' proj,?_,?_,?_⟩
  · apply Matrix.ext_of_mulVec_single
    intro j
    rw [← mulVec_mulVec,LinearMap.toMatrix'_mulVec,LinearMap.toMatrix'_mulVec,one_mulVec]
    suffices proj (inj (Pi.single j 1)) = Pi.single j 1 from this
    have r (y) : f (inj y) = b.symm y := Subtype.ext (fp _ (b.symm y).property)
    exact (congrArg b (r _)).trans (b.apply_symm_apply _)
  · intro x
    rw [LinearMap.toMatrix'_mulVec]
    exact (b.symm x).property
  · intro x hx
    rw [LinearMap.toMatrix'_mulVec,LinearMap.toMatrix'_mulVec]
    change (b.symm (b (f x))).val = x
    rw [b.symm_apply_apply,fp x hx]

end AbsoluteHodge.Bridge.Disk
