module
public import Bridge.ObsComplement

/-! Analyticity of a moving projection with fixed complement by restricting
to affine lines, and the derivative of the resulting section. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.ObsGeom
open Filter Topology Module AbsoluteHodge.Bridge.Disk
open OAI.NumberTheory.Transcendence

variable {A E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    {G : Submodule ℂ E}

theorem project_continuousAt [TopologicalSpace A] {F : A → Submodule ℂ E} {z : A}
    (h : ∀ᶠ y in 𝓝 z, IsCompl (F y) G) (hf : liftsAt F z) :
    ContinuousAt (fun y => project (F y) G) z := by
  let := FiniteDimensional.complete ℂ E
  have c := h.self_of_nhds
  obtain ⟨T,ea,ha,ma⟩ := hf.operator _ (Submodule.projection_apply_mem c)
  let B := (G.projection (F z) c.symm).toContinuousLinearMap
  let D := fun y => T y + B
  have one : D z = 1 := by
    unfold D B
    rw [ea, ← map_add, Submodule.projection_add_projection_eq_id]
    rfl
  have hd : ContinuousAt D z := ha.add continuousAt_const
  have hi : ContinuousAt (fun y => Ring.inverse (D y)) z := by
    apply ContinuousAt.comp (f := D) (g := Ring.inverse) _ hd
    rw [one]
    exact (analyticAt_inverse (𝕜 := ℂ) (1 : (E →L[ℂ] E)ˣ)).continuousAt
  apply (ha.mul hi).congr
  have hu : ∀ᶠ y in 𝓝 z, IsUnit (D y) :=
    hd.eventually (Units.isOpen.eventually_mem (show IsUnit (D z) by rw [one]; exact isUnit_one))
  filter_upwards [hu,ma,h] with y hy my cy
  exact (project_factor cy (T y) B hy my (Submodule.projection_apply_mem c.symm)).symm

theorem project_analyticAt {F : ℂ → Submodule ℂ E} {z : ℂ}
    (h : ∀ᶠ y in 𝓝 z, IsCompl (F y) G) (hf : HolExtends F z) :
    AnalyticAt ℂ (fun y => project (F y) G) z := by
  let := FiniteDimensional.complete ℂ E
  have c := h.self_of_nhds
  obtain ⟨T,ea,ha,ma⟩ := hf.operator _ (Submodule.projection_apply_mem c)
  let B := (G.projection (F z) c.symm).toContinuousLinearMap
  let D := fun y => T y + B
  have one : D z = 1 := by
    unfold D B
    rw [ea, ← map_add, Submodule.projection_add_projection_eq_id]
    rfl
  have hd : AnalyticAt ℂ D z := ha.add analyticAt_const
  have hi : AnalyticAt ℂ (fun y => Ring.inverse (D y)) z :=
    (analyticAt_inverse (𝕜 := ℂ) (1 : (E →L[ℂ] E)ˣ)).comp_of_eq hd one
  apply (ha.mul hi).congr
  have hu : ∀ᶠ y in 𝓝 z, IsUnit (D y) :=
    hd.continuousAt.eventually (Units.isOpen.eventually_mem (show IsUnit (D z) by rw [one]; exact isUnit_one))
  filter_upwards [hu,ma,h] with y hy my cy
  exact (project_factor cy (T y) B hy my (Submodule.projection_apply_mem c.symm)).symm

variable [NormedAddCommGroup A] [NormedSpace ℂ A] [FiniteDimensional ℂ A]
    {F : A → Submodule ℂ E} {z : A}

theorem line_zero (z v : A) : Tendsto (fun t : ℂ => z + t • v) (𝓝 0) (𝓝 z) := by
  have hc : Continuous (fun t : ℂ => z + t • v) := by fun_prop
  simpa using hc.tendsto 0

theorem project_scv (h : ∀ᶠ y in 𝓝 z, IsCompl (F y) G)
    (hf : ∀ᶠ y in 𝓝 z, liftsAt F y)
    (hl : ∀ᶠ y in 𝓝 z, ∀ v : A, HolExtends (fun t : ℂ => F (y + t • v)) 0) :
    AnalyticAt ℂ (fun y => project (F y) G) z := by
  let := FiniteDimensional.complete ℂ E
  apply Analytic.analyticAt_of_lines
  filter_upwards [h.eventually_nhds,hf,hl] with y hy fy ly
  refine ⟨project_continuousAt hy fy,fun v => ?_⟩
  exact (project_analyticAt ((line_zero y v).eventually hy) (ly v)).differentiableAt

end AbsoluteHodge.Bridge.ObsGeom
