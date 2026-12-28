module
public import Bridge.ScreenPPUntwist

/-! Identify the boundary value of the common analytic gauge with the prescribed limit filtration. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.Disk.LineSource.CornerChart
open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems Puiseux
open Filter Topology MumfordTate.Spec MumfordTate.Spec.Pairing IteratedPeriods.Monodromy
open scoped Matrix.Norms.Operator

variable [Digit] {W : Hall} {s : LineSource W} (a : CornerChart s.C)
  {T : s.C.TangentialMarking} {U : HodgeSystem Digit.val W s.I}
local notation "N" => logarithm (Cage.TangentialMarking.monC T s.V)

theorem extension (h : T.Tuning 0 s.V U) :
    ∃ (F : Filtration s.I) (g : a.Coordinates → Mat s.I), AnalyticAt ℂ g 0 ∧
    IsUnit (g 0) ∧ ∀ᶠ y in 𝓝 (0 : a.Coordinates),
      (U.fiber (a.point y.1)).F = push (g (y.1,0)) F ∧
      ∀ z, q z = y.2 → T.flag s.V (a.point y.1) z = monodromyShift (N) z (push (g y) F) := by
  obtain ⟨F,g,hg,unit,eq⟩ := a.untwist T (h.limit W.zero).unip
  have gg : ∀ᶠ y in 𝓝 (0 : a.Coordinates), ContinuousAt g y ∧ IsUnit (g y) :=
    (hg.eventually_analyticAt.mono fun _ hv => hv.continuousAt).and
      (hg.continuousAt.eventually (Units.isOpen.mem_nhds unit))
  have proj : Tendsto (fun y : a.Coordinates => (y.1, (0:ℂ))) (𝓝 0) (𝓝 0) :=
    (continuous_fst.prodMk continuous_const).tendsto _
  refine ⟨F,g,hg,unit,?_⟩
  filter_upwards [eq,proj.eventually gg,proj.eventually eq.eventually_nhds] with y e hu he
  refine ⟨?_,e⟩
  let l := comap Complex.im atTop
  have hx : Tendsto q l (𝓝 (0:ℂ)) := by
    rw [q_eq]
    exact (Function.Periodic.qParam_tendsto one_pos).mono_right nhdsWithin_le_nhds
  have t : Tendsto (fun z => (y.1,q z)) l (𝓝 (y.1,0)) := tendsto_const_nhds.prodMk_nhds hx
  have c := (h.limit (a.point y.1)).extend.convergesByGauges one_pos
  apply c.unique
  refine ⟨fun z => g (y.1,q z) * (g (y.1,0))⁻¹,?_,?_⟩
  · simpa [mat_mul_inv hu.2] using (hu.1.tendsto.comp t).mul_const (g (y.1,0))⁻¹
  filter_upwards [t.eventually he] with z hz
  have el : T.flag s.V (a.point y.1) z = monodromyShift (N) z (push (g (y.1,q z)) F) := hz z rfl
  change monodromyShift (N) (-z) (T.flag s.V (a.point y.1) z) = _
  rw [el,← monodromyShift_add,neg_add_cancel,monodromyShift_zero,← push_mul,
    Matrix.mul_assoc,mat_inv_mul hu.2,Matrix.mul_one]

end AbsoluteHodge.Bridge.Disk.LineSource.CornerChart
