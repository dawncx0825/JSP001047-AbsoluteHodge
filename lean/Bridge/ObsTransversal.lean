module
public import Bridge.ObsLines

/-! Testing transversality of a local section in all directions. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.ObsGeom
open Filter Topology Module AbsoluteHodge.Bridge.Disk
open OAI.NumberTheory.Transcendence MumfordTate.Spec

variable {A E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [NormedAddCommGroup A] [NormedSpace ℂ A] [FiniteDimensional ℂ A]
    {G S : Submodule ℂ E} {F : A → Submodule ℂ E} {z : A}

theorem along (z v : A) : HasDerivAt (fun t : ℂ => z + t • v) v 0 := by
  simpa using (((hasDerivAt_id' (0:ℂ)).smul_const v).const_add z)

theorem test_derivative (h : ∀ᶠ y in 𝓝 z, IsCompl (F y) G)
    (ha : AnalyticAt ℂ (fun y => project (F y) G) z)
    (le : F z ≤ S) {v : A} {u : ℂ → E}
    (hu : AnalyticAt ℂ u 0) (hm : ∀ᶠ t in 𝓝 (0:ℂ), u t ∈ F (z + t • v))
    (hd : deriv u 0 ∈ S) :
    fderiv ℂ (fun y => project (F y) G (u 0)) z v ∈ S := by
  let P := fun y => project (F y) G
  have hP := (show AnalyticAt ℂ P z from ha).differentiableAt.hasFDerivAt
  have hPv : HasDerivAt (fun t : ℂ => P (z+t • v)) (fderiv ℂ P z v) 0 := by
    have b := hP
    exact HasFDerivAt.comp_hasDerivAt_of_eq 0 b (along z v) (by simp)
  have hU := hPv.clm_apply hu.differentiableAt.hasDerivAt
  have eq : (fun t : ℂ => P (z+t • v) (u t)) =ᶠ[𝓝 0] u :=
    ((line_zero z v).eventually h).and hm |>.mono (fun t ht => project_eq ht.1 ht.2)
  have b := hU.deriv.symm.trans eq.deriv_eq
  have a : (fderiv ℂ P z v) (u 0) ∈ S := by
    rw [eq_sub_of_add_eq b]
    apply S.sub_mem hd
    simp only [zero_smul,add_zero]
    exact le (project_mem h.self_of_nhds _)
  have df := hP.clm_apply (hasFDerivAt_const (u 0) z (𝕜 := ℂ))
  change fderiv ℂ (fun y => P y (u 0)) z v ∈ S
  rw [df.fderiv]
  simpa using a

variable {ι : Type} [Fintype ι] [DecidableEq ι]
    {D : Pairing ι} {H : A → Filtration ι}

def lineStep (H : A → Filtration ι) (z : A) : Prop :=
  ∀ (v : A) (j : ℤ) (x : ι → ℂ), x ∈ H z j →
    ∃ u : ℂ → ι → ℂ, u 0 = x ∧ AnalyticAt ℂ u 0 ∧
      (∀ᶠ t in 𝓝 (0:ℂ), u t ∈ H (z + t • v) j) ∧ deriv u 0 ∈ H z (j-1)

def opposite (H : A → Filtration ι) (j : ℤ) (z : A) :=
  (H z (1-j)).comap (starLinearEquiv ℂ).toLinearMap

theorem lifts_opposite {j : ℤ} (h : liftsAt (fun y => H y (1-j)) z) :
    liftsAt (opposite H j) z := by
  intro x hx
  obtain ⟨u,hu,hc,hm⟩ := h (star x) hx
  refine ⟨fun y => star (u y),by simp only [hu,star_star],hc.star,?_⟩
  filter_upwards [hm] with y hy
  change star (star (u y)) ∈ H y (1-j)
  rwa [star_star]

theorem horizontal_of_lines (hp : ∀ᶠ y in 𝓝 z, D.Pure (H y))
    (hf : ∀ᶠ y in 𝓝 z, ∀ j, liftsAt (fun w => H w j) y)
    (hl : ∀ᶠ y in 𝓝 z, lineStep H y) :
    MumfordTate.H.VHS.Horizontal H z := by
  have c (j : ℤ) := stable_compl (G := opposite H j) (F := fun w => H w j)
    (hp.mono fun _ h => h.compl j) (hf.self_of_nhds j) (lifts_opposite (hf.self_of_nhds (1-j)))
  refine ⟨fun j => (c j).mono (fun _ h => h.2.le),?_⟩
  intro j x hx
  let G := opposite H j z
  let F := fun y => H y j
  have hc : ∀ᶠ y in 𝓝 z, IsCompl (F y) G := (c j).mono fun _ h => h.1
  have ha := project_scv hc (hf.mono fun _ h => h j) (by
    filter_upwards [hl] with y hy v w hw
    simp only [zero_smul,add_zero] at hw
    obtain ⟨u,e,a,m,_⟩ := hy v j w hw
    exact ⟨u,e,a,m⟩)
  refine ⟨fun y => project (F y) G x,
    ⟨((ContinuousLinearMap.apply ℂ (ι → ℂ) x).analyticAt _).comp ha,
      hc.mono fun y hy => project_mem hy x⟩,project_eq hc.self_of_nhds hx,?_⟩
  intro v
  obtain ⟨u,rfl,a,m,d⟩ := hl.self_of_nhds v j x hx
  exact test_derivative hc ha (hp.self_of_nhds.anti (by omega : j-1 ≤ j)) a m d

end AbsoluteHodge.Bridge.ObsGeom
