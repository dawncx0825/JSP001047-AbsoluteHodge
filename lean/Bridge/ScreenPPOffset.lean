module
public import Bridge.ScreenPPJointTube

/-! Choose a single nonzero offset inside the joint extension chart. Then the exponential cover reaches every nearby base parameter, including the origin. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.Disk.LineSource.CornerChart
open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems Puiseux
open Filter Topology MumfordTate.Spec MumfordTate.Spec.Pairing IteratedPeriods.Monodromy

variable {W : Hall} {A : Cage W} (a : CornerChart A)

abbrev Coordinates := (Fin a.n → ℂ) × ℂ

def offset (d : ℂ) (p : a.Coordinates) (j : a.Slots) : ℂ :=
  j.elim (p.2 * q (-(a.r * Complex.I))) (fun i => i.elim d (fun r => p.1 r + d))

lemma offset_cont : Continuous (fun d => a.offset d 0) := by
  apply continuous_pi
  rintro (_|(_|i)) <;> simp [offset] <;> fun_prop

lemma offset_hol (d : ℂ) : AnalyticAt ℂ (a.offset d) 0 := by
  apply AnalyticAt.pi
  rintro (_|(_|i))
  · exact analyticAt_snd.mul analyticAt_const
  · exact analyticAt_const
  · exact (((ContinuousLinearMap.proj i : (Fin a.n → ℂ) →L[ℂ] ℂ).analyticAt _).comp
      (f := Prod.fst) analyticAt_fst).add analyticAt_const

lemma offset_zero : a.offset 0 0 = 0 := by
  funext j
  rcases j with _|(_|i) <;> simp [offset]

lemma offset_lift {d : ℂ} (hd : d ≠ 0) :
    ∀ᶠ y in 𝓝 (0 : Fin a.n → ℂ), ∀ z : ℂ, ∃ v : a.Slots → ℂ,
      base v = y ∧ v none = z - a.r * Complex.I ∧ qexp v = a.offset d (y,q z) := by
  have p : ∀ᶠ y in 𝓝 (0 : Fin a.n → ℂ), ∀ i, y i + d ≠ 0 :=
    eventually_all.mpr fun i => ((continuous_apply i).add continuous_const).continuousAt.eventually_ne
      (by simpa using hd)
  filter_upwards [p] with y hy z
  let l := fun w : ℂ => Complex.log w / (2 * Real.pi * Complex.I)
  have e (w : ℂ) (hw : w ≠ 0) : q (l w) = w := by
    rw [q,show l w = _ from rfl,mul_div_cancel₀ _ Complex.two_pi_I_ne_zero,Complex.exp_log hw]
  let v : a.Slots → ℂ := fun j =>
    j.elim (z - a.r * Complex.I) (fun i => i.elim (l d) (fun r => l (y r + d)))
  refine ⟨v,?_,rfl,?_⟩
  · funext i
    change q (l (y i + d)) - q (l d) = y i
    rw [e _ (hy i),e _ hd,add_sub_cancel_right]
  · funext j
    change q (v j) = _
    rcases j with _|(_|i)
    · change q (z - a.r * Complex.I) = q z * q (-(a.r * Complex.I))
      rw [sub_eq_add_neg,q_add]
    · exact e _ hd
    · exact e _ (hy i)

lemma choose_offset (P : (a.Slots → ℂ) → Prop) (h : ∀ᶠ v in 𝓝 0, P v) :
    ∃ d : ℂ, d ≠ 0 ∧ ∀ᶠ x in 𝓝 (0 : a.Coordinates), P (a.offset d x) := by
  have h₀ : Tendsto (fun d => a.offset d 0) (𝓝[≠] (0:ℂ)) (𝓝 0) := by
    have u := a.offset_cont.tendsto 0
    rw [a.offset_zero] at u
    exact u.mono_left nhdsWithin_le_nhds
  obtain ⟨d,hd,hd'⟩ := ((eventually_mem_nhdsWithin).and (h₀.eventually h.eventually_nhds)).exists
  exact ⟨d,hd,(a.offset_hol d).continuousAt.eventually hd'⟩

end AbsoluteHodge.Bridge.Disk.LineSource.CornerChart
