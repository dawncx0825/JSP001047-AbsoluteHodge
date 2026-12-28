module
public import Bridge.ScreenPPTube

/-! Model the base by differences of disk coordinates, with one common offset. This permits nonzero lifts even when some local coordinates vanish. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.Disk.LineSource
open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems Puiseux
open Filter Topology MumfordTate.Spec MumfordTate.Spec.Pairing IteratedPeriods.Monodromy

variable {W : Hall} {A : Cage W}

structure CornerChart (A : Cage W) where
  n : ℕ
  r : ℝ
  point : (Fin n → ℂ) → W.Mark
  param : W.Mark → Fin n → ℂ
  center : param W.zero = 0
  cont : ContinuousAt param W.zero
  near : ∀ᶠ x in 𝓝 W.zero, point (param x) = x
  hol : ∀ v, ‖v‖ < 2 → Glass point v
  available : ∀ v, ‖v‖ < 2 → ∀ z : ℂ, r < z.im → A.Good (point v) z

theorem corner_exists (h : A.cusp) : Nonempty (CornerChart A) := by
  obtain ⟨d,hd,e⟩ := exists_between (A.r_pos h (W.loc W.zero))
  obtain ⟨n,t,p,hp,eq⟩ := exists_portal W.zero
  let x := view t W.zero
  have loc : ∀ᶠ u in 𝓝 x, Glass p u ∧ d < A.r (W.loc (p u)) := by
    apply hp.glass.eventually.and
    refine hp.glass.cont.eventually (p := fun w => d < A.r (W.loc w)) ?_
    rw [eq]
    exact ((A.continuous_r.comp W.loc.continuous).tendsto W.zero).eventually (lt_mem_nhds e)
  obtain ⟨a,ha,hab⟩ := Metric.eventually_nhds_iff.mp loc
  let c : ℂ := (a:ℂ) / 2
  have hc : c ≠ 0 := by unfold c; exact div_ne_zero (by exact_mod_cast ha.ne') (by norm_num)
  let f := fun y : Fin n → ℂ => x + c • y
  let g := fun s => c⁻¹ • (view t s - x)
  have hf (y) (hy : ‖y‖ < 2) : Glass p (f y) ∧ d < A.r (W.loc (p (f y))) := by
    refine hab ?_
    rw [dist_eq_norm,show f y = _ from rfl,add_sub_cancel_left,norm_smul]
    have he : ‖c‖ = a/2 := by simp [c,abs_of_pos ha]
    rw [he]
    nlinarith
  let r := -Real.log d / (2 * Real.pi)
  refine ⟨⟨n,r,p ∘ f,g,?_,?_,?_,?_,?_⟩⟩
  · simp [g,x]
  · unfold g; fun_prop
  · have ht := hp.target
    rw [eq] at ht
    filter_upwards [ht] with s hs
    simp only [Function.comp_apply,g,f,smul_inv_smul₀ hc,add_sub_cancel,hs]
  · intro y hy
    apply (hf y hy).1.comp (f := f)
    change AnalyticAt ℂ ((fun _ : Fin n → ℂ => x) + (fun _ : Fin n → ℂ => c) • (id : (Fin n → ℂ) → Fin n → ℂ)) y
    exact analyticAt_const.add (analyticAt_const.smul analyticAt_id)
  · intro y hy z hz
    have h' := (div_lt_iff₀ (show 0 < 2 * Real.pi by positivity)).mp hz
    rw [Cage.Good,norm_q]
    apply lt_trans _ (hf y hy).2
    rw [← Real.exp_log hd, Real.exp_lt_exp]
    linarith

namespace CornerChart
variable {n : ℕ}

def base (v : Option (Option (Fin n)) → ℂ) (i : Fin n) :=
  q (v (some (some i))) - q (v (some none))

lemma base_small {v : Option (Option (Fin n)) → ℂ} (hv : High 0 v) : ‖base v‖ < 2 := by
  have h (j) : ‖q (v j)‖ < 1 := by
    rw [norm_q,Real.exp_lt_one_iff]
    exact mul_neg_of_neg_of_pos (by linarith [Real.pi_pos]) (hv j)
  rw [pi_norm_lt_iff (by norm_num : (0 : ℝ) < 2)]
  intro i
  exact (norm_sub_le _ _).trans_lt (by linarith [h (some (some i)),h (some none)])

lemma base_hol (v : Option (Option (Fin n)) → ℂ) : AnalyticAt ℂ base v := by
  have h (j) : AnalyticAt ℂ (fun w : Option (Option (Fin n)) → ℂ => q (w j)) v :=
    AnalyticAt.comp (f := fun w : Option (Option (Fin n)) → ℂ => w j)
      (differentiable_q.analyticAt _) ((ContinuousLinearMap.proj j :
        (Option (Option (Fin n)) → ℂ) →L[ℂ] ℂ).analyticAt v)
  exact AnalyticAt.pi (fun i => (h (some (some i))).sub (h (some none)))

lemma base_periodic (v : Option (Option (Fin n)) → ℂ) (j) :
    base (v + Pi.single j 1) = base v := by
  have e (a) : q ((v + Pi.single j 1 : Option (Option (Fin n)) → ℂ) a) = q (v a) := by
    by_cases h : a = j <;> simp [h]
  funext i
  rw [base,e,e]
  rfl

end CornerChart
end AbsoluteHodge.Bridge.Disk.LineSource
