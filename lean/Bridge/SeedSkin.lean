module
public import Bridge.SeedSheet
public import OAI.NumberTheory.Transcendence.PeriodBounds.ReturnBounds.GeometricSheets

/-! Transfer relations over a finite extension of the rationals from an
injective complex point to the coordinate ring of a geometric component. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.SeedRetention
open MvPolynomial OAI.NumberTheory.Transcendence.PeriodBounds.ReturnBounds

theorem skin_respects {ι σ : Type} [Fintype ι] [Fintype σ] {idx : σ → ι}
    {e : Equations idx} (S : Skin ℂ e) (L : IntermediateField ℚ ℂ) [FiniteDimensional ℚ L]
    (le : L ≤ S.E) {x : ι → ℂ} (z : S.Z.A →ₐ[S.E] ℂ) (hz : Function.Injective z)
    (h : specializes x (z ∘ S.Z.b)) : S.Respects L x := by
  have hl : L ≤ algebraicClosure ℚ ℂ := by
    intro t ht
    apply mem_algebraicClosure_iff.mpr
    exact ((IsAlgebraic.of_finite ℚ (⟨t,ht⟩ : L)).isIntegral.map L.val).isAlgebraic
  let a := (IntermediateField.inclusion hl).toRingHom
  let b := (algebraMap S.E S.Z.A).comp (IntermediateField.inclusion le).toRingHom
  have hb : z.toRingHom.comp b = algebraMap L ℂ := by
    apply RingHom.ext
    intro t
    exact z.commutes (IntermediateField.inclusion le t)
  refine ⟨le,?_⟩
  intro P hp
  have hx : aeval x (MvPolynomial.map a P) = 0 := by
    rw [aeval_def,eval₂_map]
    exact hp
  have hy := h _ hx
  rw [aeval_def,eval₂_map] at hy
  apply hz
  rw [map_zero]
  change z.toRingHom (eval₂ b S.Z.b P) = 0
  rw [← eval_map,eval₂_comp,eval₂_map,hb]
  exact hy

end AbsoluteHodge.Bridge.SeedRetention
