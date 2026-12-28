module
public import Bridge.ScreenPPExtend

/-! The comparison with the nilpotent orbit admits a uniform linear bound in the cusp parameter before twisting. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.Disk.LineSource
open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems Puiseux
open Filter Topology MumfordTate.Spec MumfordTate.Spec.Pairing IteratedPeriods.Monodromy
open scoped Matrix.Norms.Operator

variable [Digit] {W : Hall} {s : LineSource W}
  {T : s.C.TangentialMarking} {U : HodgeSystem Digit.val W s.I}
local notation "N" => logarithm (Cage.TangentialMarking.monC T s.V)

theorem lip_extension (h : T.Tuning 0 s.V U) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ p in 𝓝 (W.zero, (0:ℂ)), ∀ z, q z = p.2 →
      ∃ E : Mat s.I, ‖E - 1‖ ≤ K * ‖q z‖ ∧
      T.flag s.V p.1 z = monodromyShift (N) z (push E (U.fiber p.1).F) := by
  obtain ⟨a⟩ := corner_exists s.hc
  obtain ⟨F,g,hg,unit,eq⟩ := a.extension h
  let pr : a.Coordinates → a.Coordinates := fun y => (y.1,0)
  let E := fun y => g y * (g (pr y))⁻¹
  have hp : AnalyticAt ℂ pr 0 :=
    ((ContinuousLinearMap.fst ℂ (Fin a.n → ℂ) ℂ).analyticAt (0:a.Coordinates)).prod analyticAt_const
  have he : AnalyticAt ℂ E 0 := hg.mul ((mat_inv_analytic unit).comp (f := g ∘ pr) (hg.comp (f := pr) hp))
  obtain ⟨K,V,hV,lip⟩ := he.contDiffAt.exists_lipschitzOnWith
  have ev : ∀ᶠ y in 𝓝 (0 : a.Coordinates), y ∈ V ∧ IsUnit (g y) :=
    (show ∀ᶠ y in 𝓝 (0 : a.Coordinates), y ∈ V from hV).and
      (hg.continuousAt.eventually (Units.isOpen.mem_nhds unit))
  let y := fun p : W.Mark × ℂ => (a.param p.1, p.2)
  have ty : Tendsto y (𝓝 (W.zero,(0:ℂ))) (𝓝 0) := by
    simpa [a.center] using! (a.cont.comp (x := (W.zero,(0:ℂ))) continuousAt_fst).prodMk_nhds
      (continuousAt_snd.tendsto)
  refine ⟨K,K.coe_nonneg,?_⟩
  filter_upwards [ty.eventually eq,ty.eventually ev,ty.eventually (hp.continuousAt.eventually ev),
    (continuous_fst.tendsto (W.zero,(0:ℂ))).eventually a.near] with p e hu hv ep
  change a.point (y p).1 = p.1 at ep
  rw [ep] at e
  intro z hz
  refine ⟨E (y p),?_,?_⟩
  · have h1 : E (pr (y p)) = 1 := mat_mul_inv hv.2
    have l := lip.dist_le_mul _ hu.1 _ hv.1
    rw [h1,dist_eq_norm,Prod.dist_eq] at l
    simpa [pr,y,hz] using l
  · rw [e.2 z hz,e.1,← push_mul]
    unfold E pr
    rw [Matrix.mul_assoc,mat_inv_mul hv.2,Matrix.mul_one]

end AbsoluteHodge.Bridge.Disk.LineSource
