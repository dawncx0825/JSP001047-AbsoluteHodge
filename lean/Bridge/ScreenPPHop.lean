module
public import Bridge.ScreenPPTube
public import Bridge.ScreenPPRay

/-! A bounded change in the angle and a convergent change in the base fit into one hyperbolic step. Compare Hodge norms with the fixed central ray uniformly. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.Disk.LineSource
open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems Puiseux
open Filter Topology MumfordTate.Spec MumfordTate.Spec.Pairing IteratedPeriods.Monodromy
open PP Asymptotics

variable {W : Hall} {A : Cage W} {u : Filter ℕ} {X : ℕ → W.Mark}
    {z : ℕ → ℂ}

lemma strip_dist (v : ℂ) : ‖strip v - Complex.I * v.im‖ ≤ 1 := by
  have e : strip v - Complex.I * v.im = ((strip v).re : ℂ) := by
    apply Complex.ext <;> simp [strip_im]
  rw [e,Complex.norm_real,Real.norm_of_nonneg (strip_re v).1]
  exact (strip_re v).2.le

namespace TubeChart

variable (a : TubeChart A)

lemma short_hop (hx : Tendsto X u (𝓝 W.zero)) (hz : Tendsto (fun i => (z i).im) u atTop)
    {δ : ℝ} (hd : 0 < δ) :
    ∀ᶠ i in u, ∀ j,
      ‖a.liftAt (X i) (strip (z i)) j - a.liftAt W.zero (Complex.I * (z i).im) j‖ ≤
        δ * ((a.liftAt W.zero (Complex.I * (z i).im) j).im - 0) := by
  apply eventually_all.mpr
  rintro (_|j)
  · filter_upwards [hz.eventually (eventually_ge_atTop (δ⁻¹ + a.r))] with i hi
    simp only [liftAt,Option.elim_none,sub_sub_sub_cancel_right,Complex.sub_im,
      Complex.mul_im,Complex.I_re,Complex.I_im,Complex.ofReal_re,Complex.ofReal_im,
      one_mul,mul_zero,mul_one,zero_add,add_zero,sub_zero]
    apply (strip_dist (z i)).trans
    rw [← div_le_iff₀' hd,one_div]
    exact le_sub_iff_add_le.mpr hi
  · have hj : Tendsto (fun i => a.param (X i) j) u (𝓝 (a.param W.zero j)) :=
      ((continuous_apply j).tendsto _).comp (a.cont.tendsto.comp hx)
    filter_upwards [hj.eventually (Metric.ball_mem_nhds _ hd)] with i hi
    rw [dist_eq_norm] at hi
    change ‖a.param (X i) j - a.param W.zero j‖ ≤ δ * ((a.param W.zero j).im - 0)
    simpa [a.center] using hi.le

variable [Digit] {s : LineSource W}

theorem compare (a : TubeChart s.C) (T : s.C.TangentialMarking) (hx : Tendsto X u (𝓝 W.zero)) (hz : Tendsto (fun i => (z i).im) u atTop) :
    ∀ᶠ i in u, ∀ v, s.h.polar.choose.lengthSq (T.flag s.V (X i) (strip (z i))) v ≤
      2 * s.h.polar.choose.lengthSq (T.flag s.V W.zero (Complex.I * (z i).im)) v := by
  obtain ⟨F,f⟩ := a.variation T
  obtain ⟨δ,hd,h⟩ := f.length_step
  filter_upwards [a.short_hop hx hz hd,hx.eventually a.near,hz.eventually (eventually_gt_atTop a.r)]
      with i hi e b
  have c := h _ _ (a.high_center (Complex.I * (z i).im) (by simpa using b)) hi
  simp only [periods_lift,e,a.center,a.zero] at c
  exact reverse_length (s.h.polar.choose_spec.anti _).1 (s.h.polar.choose_spec.anti _).1 c

end TubeChart
end AbsoluteHodge.Bridge.Disk.LineSource
