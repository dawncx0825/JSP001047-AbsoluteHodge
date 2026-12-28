module
public import OAI.NumberTheory.Transcendence.PeriodBounds.ReturnBounds.GeometricSheets
public import Mathlib.FieldTheory.IntermediateField.Algebraic

/-! Enlarge the field to include i before choosing the component. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.SeedRetention
open OAI.NumberTheory.Transcendence.PeriodBounds.ReturnBounds MvPolynomial

theorem ground (E : IntermediateField ℚ ℂ) [FiniteDimensional ℚ E] :
    ∃ L : IntermediateField ℚ ℂ, E ≤ L ∧ Complex.I ∈ L ∧ FiniteDimensional ℚ L := by
  have hi : IsIntegral ℚ Complex.I := IsIntegral.of_pow (by decide : 0 < 2)
    (by rw [Complex.I_sq]; exact isIntegral_one.neg)
  let T := IntermediateField.adjoin ℚ ({Complex.I} : Set ℂ)
  have : FiniteDimensional ℚ T := IntermediateField.adjoin.finiteDimensional hi
  refine ⟨E ⊔ T,le_sup_left,?_,inferInstance⟩
  exact (show T ≤ E ⊔ T from le_sup_right) (IntermediateField.subset_adjoin ℚ _ (Set.mem_singleton _))

theorem respects_down {ι σ : Type} [Fintype ι] {idx : σ → ι} {e : Equations idx}
    (S : Skin ℂ e) {E L : IntermediateField ℚ ℂ} (h : E ≤ L) {x : ι → ℂ}
    (hx : S.Respects L x) : S.Respects E x := by
  obtain ⟨hle,hu⟩ := hx
  refine ⟨h.trans hle,fun P hp => ?_⟩
  let f := (IntermediateField.inclusion h).toRingHom
  have hP : aeval x (MvPolynomial.map f P) = 0 := by
    rw [aeval_def,eval₂_map]
    exact hp
  have h' := hu _ hP
  rw [eval₂_map] at h'
  exact h'

end AbsoluteHodge.Bridge.SeedRetention
