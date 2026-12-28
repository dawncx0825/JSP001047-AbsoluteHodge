module
public import OAI.NumberTheory.Transcendence.PeriodBounds.ReturnBounds.Returns

/-! A coordinate ring map from preservation of the relations defining
a fixed affine embedding. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.SeedRetention
open OAI.NumberTheory.Transcendence.PeriodBounds
open MarkedSystems ReturnBounds MvPolynomial

theorem map_of_respects {ι σ : Type} [Fintype ι] {idx : σ → ι} {e : Equations idx}
    {W : Hall} {g : ι → W.A} (hg : Generates W g)
    (S : Skin ℂ e) (h : S.Respects W.E (W.a ∘ g)) :
    ∃ (hle : W.E ≤ S.E) (f : W.A →+* S.Z.A), f ∘ g = S.Z.b ∧
      ∀ r : W.E, f (algebraMap W.E W.A r) =
        algebraMap S.E S.Z.A (IntermediateField.inclusion hle r) := by
  obtain ⟨hle,hr⟩ := h
  let a : W.A →ₐ[W.E] ℂ := { W.a.toRingHom with commutes' := W.a.commutes }
  let π := (aeval (R := W.E) g).toRingHom
  have hs : Function.Surjective π := by
    rw [Generates,Algebra.adjoin_range_eq_range_aeval,AlgHom.range_eq_top] at hg
    exact hg
  let c := (algebraMap S.E S.Z.A).comp (IntermediateField.inclusion hle).toRingHom
  let b := eval₂Hom c S.Z.b
  have hk : RingHom.ker π ≤ RingHom.ker b := by
    intro P hp
    have hv : aeval g P = 0 := RingHom.mem_ker.mp hp
    apply RingHom.mem_ker.mpr
    apply hr P
    change aeval (fun i => a (g i)) P = 0
    rw [← comp_aeval,AlgHom.comp_apply,hv,map_zero]
  let f := RingHom.liftOfSurjective π hs ⟨b,hk⟩
  have hf (P : MvPolynomial ι W.E) : f (aeval g P) = eval₂ c S.Z.b P :=
    DFunLike.congr_fun (RingHom.liftOfSurjective_comp π hs ⟨b,hk⟩) P
  refine ⟨hle,f,?_,?_⟩
  · funext i
    change f (g i) = S.Z.b i
    simpa only [aeval_X,eval₂_X] using hf (X i)
  · intro r
    change f (algebraMap W.E W.A r) = c r
    simpa only [aeval_C,eval₂_C] using hf (C r)

end AbsoluteHodge.Bridge.SeedRetention
