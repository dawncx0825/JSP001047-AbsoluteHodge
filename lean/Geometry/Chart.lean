module

public import Geometry.Analytic
public import Mathlib.Analysis.Normed.Module.FiniteDimension

/-! A local chart for a regular holomorphic equation containing the slice. -/
public section
namespace AbsoluteHodge.Analytic
open Filter Topology Function Set
open scoped ContDiff

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [FiniteDimensional ℂ E] {S : Set E}

theorem chart (h : ¬ NoRegular S) :
    ∃ x ∈ S, ∃ H : Submodule ℂ E, H < ⊤ ∧
      ∃ (P : E →L[ℂ] H) (B : H → E), AnalyticAt ℂ B (P x) ∧
        (∀ᶠ y in 𝓝 x, y ∈ S → B (P y) = y) ∧
        (∀ᶠ z in 𝓝 (P x), P (B z) = z) := by
  classical
  have := FiniteDimensional.complete ℂ E
  unfold NoRegular at h
  push Not at h
  obtain ⟨x,hx,g,ha,hz,hn⟩ := h
  let L := fderiv ℂ g x
  have hex : ∃ v, L v ≠ 0 := by
    by_contra! h
    exact hn (ContinuousLinearMap.ext h)
  obtain ⟨w,hw⟩ := hex
  let v := (L w)⁻¹ • w
  have hv : L v = 1 := by simp [v,hw]
  let H := L.ker
  have hH : H < ⊤ := lt_top_iff_ne_top.mpr fun he => by
    have hz : L v = 0 := show v ∈ H by rw [he]; trivial
    exact one_ne_zero (hv.symm.trans hz)
  let P : E →L[ℂ] H :=
    (ContinuousLinearMap.id ℂ E - L.smulRight v).codRestrict H (by
      intro y
      change L (y - L y • v) = 0
      simp [hv])
  let F : E → E := fun y => y + (g y - L y) • v
  have eq (y) (hy : g y = 0) : F y = (P y : E) := by
    change y + (g y - L y) • v = y - L y • v
    simp [hy,sub_eq_add_neg]
  have e : F x = (P x : E) := eq _ (hz.self_of_nhds hx)
  have hp (y) : P (F y) = P y := by
    have h0 : P v = 0 := Subtype.ext (show v - L v • v = 0 by simp [hv])
    simp [F,h0]
  have hc : ContDiffAt ℂ ω F x :=
    (show AnalyticAt ℂ F x from analyticAt_id.add
      ((ha.sub (L.analyticAt x)).smul analyticAt_const)).contDiffAt
  let I := ContinuousLinearEquiv.refl ℂ E
  have hd : HasFDerivAt F (I : E →L[ℂ] E) x := by
    have hdg : HasFDerivAt g L x := ha.differentiableAt.hasFDerivAt
    have hh := (hasFDerivAt_id (𝕜 := ℂ) x).add
      ((hdg.sub L.hasFDerivAt).smul_const v)
    simp at hh
    exact hh
  have hs := hc.hasStrictFDerivAt' hd (by simp)
  let A := hc.localInverse hd (by simp)
  have hA : AnalyticAt ℂ A (F x) := (hc.to_localInverse hd (by simp)).analyticAt
  have h1 : ∀ᶠ y in 𝓝 x, A (F y) = y := hs.eventually_left_inverse
  have h2 : ∀ᶠ z in 𝓝 (F x), F (A z) = z := hs.eventually_right_inverse
  rw [e] at hA h2
  refine ⟨x,hx,H,hH,P,A ∘ H.subtypeL,hA.comp (H.subtypeL.analyticAt _),?_,?_⟩
  · filter_upwards [h1,hz] with y hy hy' hys
    change A (P y : E) = y
    rw [← eq y (hy' hys),hy]
  · filter_upwards [H.subtypeL.continuous.continuousAt.eventually h2] with z hz'
    change P (A (z : E)) = z
    rw [← hp,show F (A (z : E)) = z from hz']
    exact Subtype.ext (show (z : E) - L z • v = z by
      have h0 : L z = 0 := z.property
      simp [h0])

end AbsoluteHodge.Analytic
