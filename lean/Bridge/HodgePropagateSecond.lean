module
public import Bridge.HodgePropagateFrame

/-! A real analytic germ for a specified flat class in any degree. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.Disk
open OAI.NumberTheory.BirchSwinnertonDyer BSD Plate Sing Topology Filter
open scoped BSD.Common.Analytic

variable {R : Type} [CommRing R] {U : Set ℂ} {X : QP R} (hX : X.Proj)
  (σ : Param R U) (n p : ℤ) [SimplyConnectedSpace U] (z : U)
  {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  (e : (X.B (σ z) ℂ).slice n ≃ₗ[ℂ] E)

def bar : E →ₗ[ℝ] E where
  toFun x := e (conjugate X (σ z) n (e.symm x))
  map_add' x y := by rw [map_add,map_add,map_add]
  map_smul' a x := by
    change e (conjugate _ _ _ (e.symm (a • x))) = a • e (conjugate _ _ _ (e.symm x))
    rw [← Complex.coe_smul,← Complex.coe_smul a (e _),map_smul e.symm,← map_smul e]
    apply congrArg e
    apply Subtype.ext
    have H := bCoeff_semilinear (X.pt (σ z)) (starRingEnd ℂ).toAddMonoidHom (starRingEnd ℂ)
      (fun r y => map_mul (starRingEnd ℂ) _ _) (a : ℂ) (e.symm x).val
    rw [Complex.conj_ofReal] at H
    exact H

omit [FiniteDimensional ℂ E] in
theorem bar_frame (w : U) (x) :
    bar σ n z e (frame hX σ n z e w x) =
      frame hX σ n z e w (conjugate X (σ w) n x) := by
  change e (conjugate _ _ _ (e.symm (e _))) = e _
  rw [LinearEquiv.symm_apply_apply]
  exact congrArg e (shift_conj hX σ n (PathQ.some w z) x).symm

theorem second_extend (hv : Varies X σ) (v) (h : v ∈ second hX σ n p z e z) :
    ∃ f : ℂ → E, f z = v ∧ AnalyticAt ℝ f (z:ℂ) ∧
      ∀ᶠ w : U in 𝓝 z, f w ∈ second hX σ n p z e w := by
  obtain ⟨x,hx,rfl⟩ := h
  obtain ⟨f,a,b,c⟩ := first_extend hX σ n p z e hv _
    ⟨_,conjugate_G X _ _ _ hx,rfl⟩
  refine ⟨fun t => bar σ n z e (f t), ?_, ((bar σ n z e).toContinuousLinearMap.analyticAt _).comp b, ?_⟩
  · refine (congrArg (bar σ n z e) a).trans ?_
    exact (bar_frame hX σ n z e z _).trans (congrArg (frame hX σ n z e z) (conjugate_twice X _ _ _))
  · filter_upwards [c] with w hw
    obtain ⟨y,hy,he⟩ := hw
    rw [← he]
    exact ⟨_, conjugate_F X _ _ _ hy,(bar_frame hX σ n z e w y).symm⟩

theorem equation_on (hU : IsOpen U) (hv : Varies X σ) (v : E) :
    ∃ f : ℂ → E, AnalyticAt ℝ f (z:ℂ) ∧ ∀ᶠ w : U in 𝓝 z,
      (v ∈ first hX σ n p z e w ↔ f w = 0) := by
  classical
  let lift : ℂ → U := fun t => if ht : t ∈ U then ⟨t,ht⟩ else z
  have hl (w : U) : lift w = w := dite_eq_left w.property
  let F := first hX σ n p z e
  let G := second hX σ n (n+1-p) z e
  have hf : Extends (F ∘ lift) (z:ℂ) := by
    simp only [Extends,Function.comp_apply,hl]
    intro x hx
    obtain ⟨f,a,b,c⟩ := first_extend hX σ n p z e hv x hx
    refine ⟨f,a,b,?_⟩
    rw [← hU.isOpenEmbedding_subtypeVal.map_nhds_eq z,eventually_map]
    simpa only [hl] using c
  have hg : Extends (G ∘ lift) (z:ℂ) := by
    simp only [Extends,Function.comp_apply,hl]
    intro x hx
    obtain ⟨f,a,b,c⟩ := second_extend hX σ n _ z e hv x hx
    refine ⟨f,a,b,?_⟩
    rw [← hU.isOpenEmbedding_subtypeVal.map_nhds_eq z,eventually_map]
    simpa only [hl] using c
  obtain ⟨f,a,b⟩ := equation (Eventually.of_forall (fun t => pair hX σ n p z e (lift t))) hf hg v
  refine ⟨f,a,?_⟩
  rw [← hU.isOpenEmbedding_subtypeVal.map_nhds_eq z,eventually_map] at b
  simpa only [Function.comp_apply,hl] using b

end AbsoluteHodge.Bridge.Disk
