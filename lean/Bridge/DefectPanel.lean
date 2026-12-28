module
public import Bridge.DefectFrame
public import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.PeriodSystem

/-! In a sound panel the period matrix is continuous and the filtration
is the image of an algebraic projector. These give the required lifts
even after a fixed linear projection to one cohomological degree. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.Disk
open OAI.NumberTheory.BirchSwinnertonDyer BSD Common Plate Sing Topology Filter
open OAI.NumberTheory.Transcendence PeriodBounds.MarkedSystems PeriodBounds.ReturnBounds
open scoped BSD.Common.Analytic

variable {W : Hall} {Y : QP W.A} (hY : Y.Proj) {n : ℤ}
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    (e : fiber Y n W.zero ≃ₗ[ℂ] E)
    {ℓ : ℕ} [Fact ℓ.Prime] {I : Type} [Fintype I] [DecidableEq I]
    {V : Panel ℓ W I}

theorem panel_liftsAt (hV : V.Sound) (p : ℤ) (x : W.Mark) :
    liftsAt (fun t => (V.fiber t).F p) x := by
  obtain ⟨f,hf⟩ := hV.alg p
  intro v hv
  dsimp only at hv ⊢
  rw [hf.flag] at hv
  obtain ⟨u,rfl⟩ := hv
  let B (t : W.Mark) := (V.P t).val * f.map (W.eval t)
  have hB : Continuous B := (Units.continuous_val.comp hV.cont).matrix_mul
    (continuous_matrix fun i j => (Sol.continuous_apply (f i j)).comp W.loc.continuous)
  refine ⟨fun t => (B t).mulVecLin u,rfl,(hB.matrix_mulVec continuous_const).continuousAt,?_⟩
  apply Eventually.of_forall
  intro t
  rw [hf.flag]
  exact ⟨u,rfl⟩

omit [FiniteDimensional ℂ E] in
theorem mapped_liftsAt (hV : V.Sound) (L : (I → ℂ) →ₗ[ℂ] E)
    (p : ℤ) (x : W.Mark) :
    liftsAt (fun t => ((V.fiber t).F p).map L) x := by
  rintro _ ⟨v,hv,rfl⟩
  obtain ⟨f,ef,hf,em⟩ := panel_liftsAt hV p x v hv
  exact ⟨L ∘ f,congrArg L ef,L.continuous_of_finiteDimensional.continuousAt.comp hf,
    em.mono fun t ht => ⟨_,ht,rfl⟩⟩

theorem measured_continuous (v : fiber Y n W.zero) (p : ℤ)
    (hV : V.Sound) (L : (I → ℂ) →ₗ[ℂ] E)
    (hF : ∀ t j, markedF hY e j t = ((V.fiber t).F j).map L) :
    Continuous (fun t => e (measured hY v p t)) := by
  have lift (t : W.Mark) (j : ℤ) : liftsAt (markedF hY e j) t := by
    rw [show markedF hY e j = fun s => ((V.fiber s).F j).map L from funext fun s => hF s j]
    exact mapped_liftsAt hV L _ _
  exact continuous_iff_continuousAt.mpr fun t => measured_continuousAt hY e p v t (lift t _) (lift t _)

end AbsoluteHodge.Bridge.Disk
