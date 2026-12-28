module
public import Bridge.ScreenPPTie

/-! A pure band retains its phase tests on either slice. The test along a geodesic to the cold or hot anchor survives in any representative. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.PP

open OAI.NumberTheory.Transcendence.PeriodBounds
open OAI.NumberTheory.Transcendence.Schanuel.Circuit
open OAI.NumberTheory.Transcendence.Schanuel.MovingFlags
open Filter _root_.Topology LimitStates CuspComparison FullBand Arena
open scoped Alphabet unitInterval

attribute [local instance] FullBandLaws.holds

variable [Digit] {Ω : Type} {B : Batch Ω} [B.VanishingBatch] {t : Therm}
    {K : LogScale B.U} {ι : Type} [Fintype ι] {κ : Type} {q : κ → Query ι}
    {x y : Raw B.deep (FullLabels ι)} {a : FullBand B t ι}
    {m : ∀ i, Meter (B.arena i)}

lemma scan_anchor (s : AsymptoticMeasurements B.U K.height m) (q : Query ι) (v : ℝ) :
    Pass B.deep.U (depthK (B:=B) K) id (fun i => m i.1) v
      (Raw.anchor B.deep (FullLabels ι) v) (fun _ => ask q) := by
  rintro Q _ w hw ⟨d,b⟩
  obtain ⟨_,L⟩ := s.laws
  apply faint_of_bound (faint_const (depth_season s).grows (4 * (‖q‖ * |d|)))
  refine .of_forall fun i => ⟨(L i.1).nonneg .., (L i.1).lower
    (caps_anchor _ (le_refl v) le_rfl).lower (by positivity) (hw i) ?_⟩
  intro x j
  rw [tone,norm_mul]
  have u : ‖fracVec x‖ ≤ 1 := by
    apply (pi_norm_le_iff_of_nonneg zero_le_one).mpr
    exact fun j => by rw [fracVec,Real.norm_eq_abs,abs_of_nonneg (Int.fract_nonneg _)]
                      exact (Int.fract_lt_one _).le
  exact mul_le_mul ((q.le_opNorm _).trans (mul_le_of_le_one_right (norm_nonneg _) u))
    ((b i j).trans (le_abs_self d)) (norm_nonneg _) (norm_nonneg _)

lemma heard_shown (tr : B.Trace K) (s : AsymptoticMeasurements B.U K.height m)
    (h : x.Shows a.full) (g : ∀ j, scan K m t x (q j)) : Heard K m q a := by
  apply heard a.shows
  intro j
  apply (g j).move (depth_season s)
  apply faint_of_sq (.of_forall fun _ => dist_nonneg)
  have hx := h
  have hy := a.shows.full
  rw [← fullIn_default] at hx hy
  exact (deepRate_iff tr (u := default) (x := x) (y := a.rep.full) hx hy).mpr
    (by rw [sq_self,map_zero])

omit [Digit] in
def fraction (t : Therm) (v : t.Span) : I :=
  ⟨(v - t.l)/t.width, div_nonneg (sub_nonneg.mpr v.2.1) t.width_nonneg,
    div_le_of_le_mul₀ t.width_nonneg zero_le_one (by rw [one_mul]; exact sub_le_sub_right v.2.2 _)⟩

omit [Digit] in
lemma split_point (v : t.Span) :
    t.l + fraction t v * (t.u - t.l) = (v : ℝ) := by
  change t.l + ((v:ℝ)-t.l)/(t.u-t.l)*(t.u-t.l) = _
  rw [div_mul_cancel_of_imp (by have := v.2.1; have := v.2.2; intro; linarith),add_sub_cancel]

lemma Heard.low (tr : B.Trace K) (s : AsymptoticMeasurements B.U K.height m)
    (h : Heard K m q a) (pa : a.Pure) (v : t.Span) : Heard K m q (a.sliceLow v) := by
  obtain ⟨x,r,c,g⟩ := h.shows
  have f := pa default
  rw [fullIn_default] at f
  have e := (Raw.shows_anchor B.deep (FullLabels ι) t.l).geo r (fraction t v)
  rw [f.geo_cold,split_point,← full_sliceLow] at e
  apply heard_shown tr s e
  intro j
  have m := (scan_anchor s (q j) t.l).chord (g j) (depth_season s) (fraction t v)
  rw [show (1-(fraction t v:ℝ))*t.l + fraction t v * t.u = (v:ℝ) by
    linear_combination split_point v] at m
  exact m

lemma Heard.high (tr : B.Trace K) (s : AsymptoticMeasurements B.U K.height m)
    (h : Heard K m q a) (pa : a.Pure) (v : t.Span) : Heard K m q (a.sliceHigh v) := by
  obtain ⟨x,r,c,g⟩ := h.shows
  have f := pa default
  rw [fullIn_default] at f
  have e := r.geo (Raw.shows_anchor B.deep (FullLabels ι) t.u) (fraction t v)
  rw [f.geo_hot,split_point,← full_sliceHigh] at e
  apply heard_shown tr s e
  intro j
  have m := (g j).chord (scan_anchor s (q j) t.u) (depth_season s) (fraction t v)
  rw [show (1-(fraction t v:ℝ))*t.u + fraction t v * t.u = t.u by ring] at m
  exact m

end AbsoluteHodge.Bridge.PP
