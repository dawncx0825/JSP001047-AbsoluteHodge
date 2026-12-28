module
public import Bridge.ScreenPPOffset

/-! Untwist at all nearby parameters using one fixed nonzero offset. The resulting matrix is analytic across the entire local cusp divisor. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.Disk.LineSource.CornerChart
open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems Puiseux
open Filter Topology MumfordTate.Spec MumfordTate.Spec.Pairing IteratedPeriods.Monodromy
open scoped Matrix.Norms.Operator

variable [Digit] {W : Hall} {s : LineSource W} (a : CornerChart s.C) (T : s.C.TangentialMarking)
local notation "N" => logarithm (Cage.TangentialMarking.monC T s.V)

theorem untwist (hu : IsNilpotent (T.monC s.V - 1)) :
    ∃ (F : Filtration s.I) (g : a.Coordinates → Mat s.I), AnalyticAt ℂ g 0 ∧
    IsUnit (g 0) ∧ ∀ᶠ y in 𝓝 (0 : a.Coordinates), ∀ z, q z = y.2 →
      T.flag s.V (a.point y.1) z = monodromyShift (N) z (push (g y) F) := by
  obtain ⟨F,u,h,u₀,eq⟩ := a.joint T hu
  obtain ⟨P,hP,sub⟩ := eq
  have good : ∀ᶠ v in 𝓝 0, v ∈ P ∧ AnalyticAt ℂ u v ∧ IsUnit (u v) :=
    (eventually_mem_set.mpr hP).and (h.eventually_analyticAt.and
      (h.continuousAt.eventually (Units.isOpen.mem_nhds u₀)))
  obtain ⟨d,hd,he⟩ := a.choose_offset _ good
  let b : ℂ := -(a.r * Complex.I)
  let g := fun y => NormedSpace.exp (b • (N)) * u (a.offset d y)
  obtain ⟨_,at₀,unit⟩ := he.self_of_nhds
  refine ⟨F,g,analyticAt_const.mul (at₀.comp (a.offset_hol d)),(Matrix.isUnit_exp _).mul unit,?_⟩
  filter_upwards [he, (continuous_fst.tendsto (0 : a.Coordinates)).eventually (a.offset_lift hd)]
    with y hy lift z hz
  obtain ⟨v,hv,hz',hv'⟩ := lift z
  have mem : qexp v ∈ P := by rw [hv',hz]; exact hy.1
  have e : a.sheet T v = push (NormedSpace.exp (v none • (N)) * u (qexp v)) F :=
    sub (a := v) mem
  rw [sheet,hv,hz',sub_add_cancel,hv',hz,push_mul] at e
  rw [e,show z - a.r * Complex.I = z + b from rfl]
  change monodromyShift (N) (z+b) (push (u (a.offset d y)) F) = _
  rw [monodromyShift_add]
  unfold g
  rw [push_mul]
  rfl

end AbsoluteHodge.Bridge.Disk.LineSource.CornerChart
