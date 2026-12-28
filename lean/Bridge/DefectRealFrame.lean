module
public import Bridge.DefectFrame

/-! Choose a frame in the Betti space in which conjugation is coordinatewise. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.Disk
open OAI.NumberTheory.BirchSwinnertonDyer BSD Common Plate Sing
open scoped Common.Analytic ComplexConjugate
variable {R : Type} [CommRing R] (X : QP R) (s : R →+* ℂ) (n : ℤ)

theorem conjugate_smul (c : ℂ) (x : ((X.B s ℂ).slice n)) :
    conjugate X s n (c • x) = conj c • conjugate X s n x :=
  Subtype.ext (bCoeff_semilinear (X.pt s) (starRingEnd ℂ).toAddMonoidHom
      (starRingEnd ℂ) (fun _ _ => map_mul (starRingEnd ℂ) _ _) c x.val)

theorem real_frame (h : X.Proj) [CompactSpace (X.space.pt s)] :
    ∃ (ι : Type) (_ : Fintype ι) (e : ((X.B s ℂ).slice n) ≃ₗ[ℂ] (ι → ℂ)),
      ∀ x, e (conjugate X s n x) = star (e x) := by
  classical
  let S := {v : ((X.B s ℂ).slice n) | conjugate X s n v = v}
  have hs (v : ((X.B s ℂ).slice n)) : v + conjugate X s n v ∈ Submodule.span ℂ S := by
    apply Submodule.subset_span
    change conjugate X s n _ = _
    rw [map_add,conjugate_twice,add_comm]
  have hS : ⊤ ≤ Submodule.span ℂ S := by
    intro x _
    have a := hs (Complex.I • x)
    rw [conjugate_smul, Complex.conj_I] at a
    have b := (Submodule.span ℂ S).smul_mem (-Complex.I) a
    rw [smul_add,smul_smul,smul_smul,neg_mul,Complex.I_mul_I,neg_neg,one_smul,
      neg_mul_neg,Complex.I_mul_I,neg_one_smul] at b
    have c := (Submodule.span ℂ S).smul_mem ((2:ℂ)⁻¹)
      ((Submodule.span ℂ S).add_mem (hs x) b)
    convert c using 1
    module
  obtain ⟨T,ht,hsp,hi⟩ := exists_linearIndependent ℂ S
  let B : Module.Basis T ℂ ((X.B s ℂ).slice n) := Module.Basis.mk hi (by rw [Subtype.range_val,hsp]; exact hS)
  have := finite_slice X s n h
  have : Finite T := hi.finite
  let := Fintype.ofFinite T
  refine ⟨T,inferInstance,B.equivFun,fun x => ?_⟩
  apply B.equivFun.symm.injective
  rw [LinearEquiv.symm_apply_apply,Module.Basis.equivFun_symm_apply]
  conv_lhs => rw [← B.sum_repr x,map_sum]
  apply Finset.sum_congr rfl
  intro i _
  have hbi : conjugate X s n (B i) = B i := by
    unfold B
    rw [Module.Basis.mk_apply]
    exact ht i.property
  rw [conjugate_smul,hbi]
  rfl

end AbsoluteHodge.Bridge.Disk
