module
public import OAI.NumberTheory.Transcendence.PeriodBounds.FlagInterpolation.Interpolation.EnergyRecovery
public import OAI.NumberTheory.Transcendence.PeriodBounds.FlagInterpolation.Interpolation.StateInterpolation
public import OAI.NumberTheory.Transcendence.PeriodBounds.FlagInterpolation.UltraproductFlags

/-! Pull the disk back from moving coordinates on the half disk.
The projection and horizontal frame theorems then suffice for the
interpolation law on every admissible shrinking radius. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.PP
open OAI.NumberTheory.Transcendence.PeriodBounds
open OAI.NumberTheory.Transcendence.Schanuel.MovingFlags
open Matrix Filter LimitStates FlagInterpolation FlagInterpolation.TransverseCharts Metric

variable {Ω I : Type} {u : Ultrafilter Ω} [Fintype I] [DecidableEq I]

lemma sample_zoom (F : Ω → ℂ → Tape ℂ I) {d : Ω → I → ℝ}
    (hd : ∀ᶠ i in u, ∀ j, 0 < d i j) (r : Ω → ℝ) (hr : ∀ i, 0 < r i)
    {z z' : Ω → ℂ} (he : ∀ᶠ i in u, z' i = z i / r i) :
    push (gauge u d) (sample u (zoomFlag d r F) z') = sample u F z := by
  rw [FlagInterpolation.gauge, sample, ← fuse_push]
  apply fuse_congr
  filter_upwards [hd,he] with i pos eq
  change push (scaleD (d i)) (push (scaleD (d i))⁻¹ (F i (r i * z' i))) = _
  rw [push_right (scaleD_unit pos),eq,mul_div_cancel₀ _ (by exact_mod_cast (hr i).ne')]

variable [Digit] [Arena.Facts] {B : Batch Ω} {t : Therm}
    {S : Station B t} {ξ : Splits} {w : I → ℤ} {d : Ω → I → ℝ} {H : Ω → Region}

lemma pull_zoom {D : LogScale B.U} {c : ℝ} (hc : 0 < c)
    {F : Ω → ℂ → Tape ℂ I} {G : Tape (UltraGerm B.U ℂ) I}
    (hd : ComparableFrames S.K w d)
    (fill : FillsOn t.l t.u (fun _ => 1/2)
      (scenes S ξ w d H (zoomFlag d (zoom D (c/2)) F) G)) :
    FillsOn t.l t.u (zoom D c)
      (fun z => (S.assignedFlags ξ).obj H (.two w (sample B.U F z) G)) := by
  let r := zoom D (c/2)
  have hr (i) : 0 < r i := Real.exp_pos _
  have ev : ∀ᶠ i in B.U, r i ≤ 1/2 := by
    have lim := Real.tendsto_exp_neg_atTop_nhds_zero.comp
      (D.grows.const_mul_atTop (half_pos hc))
    simpa only [r,zoom,Function.comp_apply,neg_mul] using
      lim.eventually (ge_mem_nhds (show (0:ℝ) < 1/2 by norm_num))
  let q (i : Ω) (z : ℂ) := if r i ≤ 1/2 then z / r i else 0
  have maps i : Set.MapsTo (q i) (closedBall 0 (zoom D c i)) (closedBall 0 (1/2)) := by
    intro z hz
    rw [mem_closedBall_zero_iff] at hz ⊢
    unfold q
    split
    next h =>
      rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (hr i),
        div_le_iff₀ (hr i)]
      have sq : zoom D c i = r i * r i := by
        unfold r zoom
        rw [← Real.exp_add]
        congr 1
        ring
      exact hz.trans (sq.trans_le (mul_le_mul_of_nonneg_right h (hr i).le))
    next => norm_num
  obtain ⟨p,pool,showing⟩ := fill
  refine ⟨fun i z => p i (q i z),fun i => ⟨?_,fun z hz => (pool i).2 _ (maps i hz)⟩,?_⟩
  · refine (pool i).1.comp (g := q i) ?_ ?_ (maps i)
    · unfold q; split_ifs <;> fun_prop
    · unfold q; split_ifs <;> fun_prop
  · intro z hz
    let z' i := q i (z i)
    have test : ∀ᶠ i in B.U, ‖z' i‖ ≤ 1/2 :=
      hz.mono fun i hi => mem_closedBall_zero_iff.mp (maps i (mem_closedBall_zero_iff.mpr hi))
    have h := showing z' test
    have he : ∀ᶠ i in B.U, z' i = z i / r i := ev.mono fun i hi => ite_eq_left hi
    rw [scenes, sample_zoom F hd.pos r hr he] at h
    exact h

omit [Digit] [Arena.Facts] in
theorem bill_of_tracking [Projection] (track : Tracking) : Bill where
  toFacts := inferInstance
  slides := by
    intro _ Ω B _ _ t S P σ h m ξ gen I _ _ M w H F G b c D hw wid fin scene fits hb hc pitch
    have hd := ComparableFrames.unrounded S.K w
    have view := track scene hd pitch hb.1 (half_pos hc)
    obtain ⟨p,range,U,hu⟩ := view.centers
    obtain ⟨_,g,cam,_⟩ := view.build hu
    have read := (Projection.play h m gen range cam).transmit hd hw wid fin
    exact pull_zoom hc hd (read.2 fits).all.fills

end AbsoluteHodge.Bridge.PP
