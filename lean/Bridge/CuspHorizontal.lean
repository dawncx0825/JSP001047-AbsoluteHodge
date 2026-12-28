module
public import Bridge.CuspDense
public import Bridge.OrbitRealPowerDisk
public import Bridge.ScreenPPRay
import OAI.NumberTheory.Transcendence.IteratedPeriods.UniformPeriodEstimates

/-! Uniform period bounds and the marked coordinate lift give Griffiths transversality of the limit. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.Disk.Shore
open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems Puiseux HodgeBounds SchwarzBounds
open Matrix Filter Topology MumfordTate.Spec IteratedPeriods.Monodromy PP


open LineSource
set_option maxHeartbeats 1800000
variable {H : Hall} {C : Cage H} {T : C.TangentialMarking}
    {p : ℕ} [Fact p.Prime] {I : Type} [Fintype I] [DecidableEq I]
    {V : HodgeSystem p C.W I} {U : HodgeSystem p H I}

private theorem moving_disk (h : V.IntegralVariation 0) (T : C.TangentialMarking)
    (x : H.Mark) (r : ℝ) (good : ∀ z : ℂ, r < z.im → C.Good x z) :
    IsPolarizedPeriodDisk h.polar.choose 0 (T.monC V) r (T.flag V x) := by
  refine {
    integral := ⟨_,turn_change h.bettiIntegral _ _
      (T.loc_step (C.exists_good T.cusp H.zero).choose_spec)⟩
    isom := h.polar.choose_spec.isom _ _
      (T.loc_step (C.exists_good T.cusp H.zero).choose_spec)
    pure := fun z _ => h.polar.choose_spec.anti _
    step := fun z hz => ?_
    horizontal := fun z hz => ?_ }
  · unfold Cage.TangentialMarking.monC
    rw [T.mon_shift _ (good z hz)]
    exact shift_flag h.horizontal _ _ _
  · have g := LineSource.glass_atZ T (x := fun _ => x) (z := id)
      ⟨continuousAt_const,fun _ => analyticAt_const⟩ analyticAt_id (good z hz)
    exact h.horizontal _ _ g.cont g.hol

theorem tuning_moving (h : T.Tuning 0 V U) : U.Horizontal := by
  intro E _ _ _ x u hc ha
  have hx : Glass x u := ⟨hc,ha⟩
  obtain ⟨d,hd,lt⟩ := exists_between (C.r_pos T.cusp (H.loc (x u)))
  let r := -Real.log d / (2 * Real.pi)
  let f := fun v => T.flag V (x v)
  have near : ∀ᶠ v in 𝓝 u, Glass x v ∧ ∀ z : ℂ, r < z.im → C.Good (x v) z := by
    refine hx.eventually.and ?_
    filter_upwards [hc.eventually ((C.continuous_r.comp H.loc.continuous).tendsto
      (x u) |>.eventually (lt_mem_nhds lt))] with v hv z hz
    have h' := (div_lt_iff₀ (show 0 < 2 * Real.pi by positivity)).mp hz
    rw [Cage.Good,norm_q]
    apply lt_trans _ hv
    rw [← Real.exp_log hd, Real.exp_lt_exp]
    linarith
  have disk := moving_disk h.waltz T _ _ near.self_of_nhds.2
  obtain ⟨c,b⟩ := exists_uniformPeriodBound h.waltz.polar.choose 0 disk.quasiUnipotent
  refine (b.horizontal_limitFlag (f := f) (r := r) ?_).congr ?_
  · filter_upwards [near] with v hv
    exact ⟨moving_disk h.waltz T _ _ hv.2,fun z hz => by
      have g := glass_atZ T (z := fun _ => z) hv.1 analyticAt_const (hv.2 _ hz)
      exact h.waltz.horizontal _ _ g.cont g.hol⟩
  · filter_upwards [near] with v hv
    exact flag_limit (moving_disk h.waltz T _ _ hv.2) (h.limit _)

#print axioms tuning_moving
end AbsoluteHodge.Bridge.Disk.Shore
