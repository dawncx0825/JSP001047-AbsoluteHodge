module
public import Bridge.ScreenPPCayley

/-! Construct a horizontal variation on one common tube in the base and cusp variables. The vertical line through its center is the given period disk. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.Disk.LineSource
open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems Puiseux
open Filter Topology MumfordTate.Spec MumfordTate.Spec.Pairing IteratedPeriods.Monodromy

variable {W : Hall} {A : Cage W}
structure TubeChart (A : Cage W) where
  n : ℕ
  r : ℝ
  point : (Fin n → ℂ) → W.Mark
  param : W.Mark → Fin n → ℂ
  zero : point (fun _ => Complex.I) = W.zero
  center : param W.zero = fun _ => Complex.I
  cont : ContinuousAt param W.zero
  near : ∀ᶠ x in 𝓝 W.zero, point (param x) = x
  hol : ∀ v, High 0 v → Glass point v
  available : ∀ v, High 0 v → ∀ z : ℂ, r < z.im → A.Good (point v) z

theorem tube_exists (h : A.cusp) : Nonempty (TubeChart A) := by
  obtain ⟨d,hd,e⟩ := exists_between (A.r_pos h (W.loc W.zero))
  obtain ⟨n,g,b,gs,bs,c,inv,hg⟩ := high_chart W.zero
    (fun x => d < A.r (W.loc x))
    (((A.continuous_r.comp W.loc.continuous).tendsto W.zero).eventually (lt_mem_nhds e))
  let r := -Real.log d / (2 * Real.pi)
  refine ⟨⟨n,r,g,b,gs,bs,c,inv,fun v hv => (hg v hv).1,?_⟩⟩
  intro v hv z hz
  have h' := (div_lt_iff₀ (show 0 < 2 * Real.pi by positivity)).mp hz
  rw [Cage.Good,norm_q]
  apply lt_trans _ (hg v hv).2
  rw [← Real.exp_log hd, Real.exp_lt_exp]
  linarith

namespace TubeChart

variable (a : TubeChart A)

def liftAt (x : W.Mark) (z : ℂ) : Option (Fin a.n) → ℂ :=
  fun i => Option.elim i (z - a.r * Complex.I) (a.param x)

lemma vertical (z : ℂ) : (a.liftAt W.zero z) ∘ some = fun _ => Complex.I := a.center

theorem high_center (z : ℂ) (hz : a.r < z.im) :
    High 0 (a.liftAt W.zero z) := by
  rintro (_|i)
  · simpa [liftAt] using sub_pos.mpr hz
  · change 0 < (a.param W.zero i).im
    simp [a.center]

theorem good_center (z : ℂ) (hz : a.r < z.im) : A.Good W.zero z := by
  rw [← a.zero]
  exact a.available _ (fun _ => by simp) z hz

variable [Digit] {s : LineSource W} (a : TubeChart s.C) (T : s.C.TangentialMarking)

def periods (v : Option (Fin a.n) → ℂ) : Filtration s.I :=
  T.flag s.V (a.point (v ∘ some)) (v none + a.r * Complex.I)

lemma periods_lift (x : W.Mark) (z : ℂ) :
    a.periods T (a.liftAt x z) = T.flag s.V (a.point (a.param x)) z := by
  change T.flag s.V (a.point (a.param x)) (z - a.r * Complex.I + a.r * Complex.I) = _
  rw [sub_add_cancel]

set_option maxHeartbeats 720000 in
theorem variation : ∃ F, s.h.polar.choose.Variation 0 (a.periods T) F := by
  apply Pairing.variation
  · exact fun _ _ => (s.h.polar.choose_spec.anti _).1
  intro v hv
  have e : High 0 (v ∘ some) := fun i => hv (some i)
  let f := fun u : Option (Fin a.n) → ℂ => u ∘ some
  have hf : AnalyticAt ℂ f v := by
    apply AnalyticAt.pi
    exact fun i => (ContinuousLinearMap.proj (some i) :
      (Option (Fin a.n) → ℂ) →L[ℂ] ℂ).analyticAt v
  have hz : AnalyticAt ℂ (fun u : Option (Fin a.n) → ℂ => u none + a.r * Complex.I) v :=
    ((ContinuousLinearMap.proj none : (Option (Fin a.n) → ℂ) →L[ℂ] ℂ).analyticAt v).add analyticAt_const
  have pt : Glass (a.point ∘ f) v := (a.hol _ e).comp (f := f) hf
  exact flag_horizontal T pt hz (a.available _ e _ (by simpa using hv none))

end TubeChart
end AbsoluteHodge.Bridge.Disk.LineSource
