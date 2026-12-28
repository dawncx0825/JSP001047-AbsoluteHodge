module
public import Bridge.ScreenPPRay
import OAI.NumberTheory.Transcendence.IteratedPeriods.UniformPeriodEstimates

/-! Uniform period bounds and the marked coordinate lift give Griffiths transversality of the limit. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.Disk.LineSource
open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems Puiseux HodgeBounds SchwarzBounds
open Matrix Filter Topology MumfordTate.Spec IteratedPeriods.Monodromy PP

variable [Digit] {W : Hall} {s : LineSource W}
    {T : s.C.TangentialMarking} {U : HodgeSystem Digit.val W s.I}

theorem tuning_horizontal (h : T.Tuning 0 s.V U) : U.Horizontal := by
  intro E _ _ _ x u hc ha
  have hx : Glass x u := ⟨hc,ha⟩
  obtain ⟨d,hd,lt⟩ := exists_between (s.C.r_pos s.hc (W.loc (x u)))
  let r := -Real.log d / (2 * Real.pi)
  let f := fun v => T.flag s.V (x v)
  have near : ∀ᶠ v in 𝓝 u, Glass x v ∧ ∀ z : ℂ, r < z.im → s.C.Good (x v) z := by
    refine hx.eventually.and ?_
    filter_upwards [hc.eventually ((s.C.continuous_r.comp W.loc.continuous).tendsto
      (x u) |>.eventually (lt_mem_nhds lt))] with v hv z hz
    have h' := (div_lt_iff₀ (show 0 < 2 * Real.pi by positivity)).mp hz
    rw [Cage.Good,norm_q]
    apply lt_trans _ hv
    rw [← Real.exp_log hd, Real.exp_lt_exp]
    linarith
  have disk := halfPlane T _ _ near.self_of_nhds.2
  obtain ⟨c,b⟩ := exists_uniformPeriodBound s.h.polar.choose 0 disk.quasiUnipotent
  refine (b.horizontal_limitFlag (f := f) (r := r) ?_).congr ?_
  · filter_upwards [near] with v hv
    exact ⟨halfPlane T _ _ hv.2,fun z hz => flag_horizontal T (z := fun _ => z) hv.1
      analyticAt_const (hv.2 _ hz)⟩
  · filter_upwards [near] with v hv
    exact flag_limit (halfPlane T _ _ hv.2) (h.limit _)

end AbsoluteHodge.Bridge.Disk.LineSource
