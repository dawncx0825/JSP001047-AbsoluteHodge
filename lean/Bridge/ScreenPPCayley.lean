module
public import Bridge.ScreenPPHalfPlane

/-! Parametrize a small neighborhood on the marking cover by a product of upper half-planes. Record an analytic parametrization and its continuous inverse germ. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.Disk.LineSource
open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems Puiseux
open Filter Topology MumfordTate.Spec MumfordTate.Spec.Pairing IteratedPeriods.Monodromy

def roll (z : ℂ) := (z-Complex.I)/(z+Complex.I)
def unroll (z : ℂ) := Complex.I*(1+z)/(1-z)

lemma roll_analytic {z : ℂ} (h : 0 < z.im) : AnalyticAt ℂ roll z := by
  apply (analyticAt_id.sub analyticAt_const).div (analyticAt_id.add analyticAt_const)
  intro e
  have a := congrArg Complex.im e
  change (z + Complex.I).im = (0:ℂ).im at a
  simp at a
  linarith

lemma roll_norm {z : ℂ} (h : 0 < z.im) : ‖roll z‖ < 1 := by
  have p : ‖z-Complex.I‖ < ‖z+Complex.I‖ := by
    apply lt_of_pow_lt_pow_left₀ (n := 2) (norm_nonneg _)
    rw [Complex.sq_norm,Complex.sq_norm,Complex.normSq_apply,Complex.normSq_apply]
    simp only [Complex.sub_re,Complex.sub_im,Complex.add_re,Complex.add_im,Complex.I_re,Complex.I_im]
    nlinarith
  rw [roll,norm_div,div_lt_one ((norm_nonneg _).trans_lt p)]
  exact p

lemma roll_unroll {z : ℂ} (h : z ≠ 1) : roll (unroll z) = z := by
  have ne : 1 - z ≠ 0 := sub_ne_zero.mpr h.symm
  have eq : unroll z + Complex.I = 2 * Complex.I / (1-z) := by unfold unroll; field_simp; ring
  rw [roll,eq]
  unfold unroll
  field_simp
  ring

variable {ι : Type} [Fintype ι] (x : ι → ℂ) (a : ℝ)

def windIn (z : ι → ℂ) (i : ι) := x i + (a:ℂ) * roll (z i)
def windOut (y : ι → ℂ) (i : ι) := unroll ((y i-x i)/(a:ℂ))

lemma windIn_hol {z : ι → ℂ} (h : High 0 z) : AnalyticAt ℂ (windIn x a) z := by
  apply AnalyticAt.pi
  intro i
  have v : AnalyticAt ℂ (fun w : ι → ℂ => w i) z :=
    (ContinuousLinearMap.proj i : (ι → ℂ) →L[ℂ] ℂ).analyticAt z
  have k : AnalyticAt ℂ (fun w : ι → ℂ => roll (w i)) z :=
    AnalyticAt.comp (f := fun w : ι → ℂ => w i) (roll_analytic (h i)) v
  exact analyticAt_const.add (analyticAt_const.mul k)

lemma windIn_mem (ha : 0 < a) {z : ι → ℂ} (h : High 0 z) :
    windIn x a z ∈ Metric.ball x a := by
  rw [Metric.mem_ball,dist_eq_norm,pi_norm_lt_iff ha]
  intro i
  simp only [Pi.sub_apply,windIn,add_sub_cancel_left,norm_mul,Complex.norm_real,Real.norm_of_nonneg ha.le]
  exact mul_lt_of_lt_one_right ha (roll_norm (h i))

omit [Fintype ι] in
lemma windOut_center : windOut x a x = fun _ => Complex.I := by
  ext1 i
  simp [windOut,unroll]

omit [Fintype ι] in
lemma windOut_cont : ContinuousAt (windOut x a) x := by
  apply continuousAt_pi.mpr
  intro i
  unfold windOut unroll
  fun_prop (disch := simp)

lemma windIn_out (ha : 0 < a) : ∀ᶠ y in 𝓝 x, windIn x a (windOut x a y) = y := by
  have p : ∀ᶠ y in 𝓝 x, ∀ i, (y i - x i)/(a:ℂ) ≠ 1 :=
    eventually_all.mpr fun i => (show ContinuousAt (fun y => (y i-x i)/(a:ℂ)) x from (((continuous_apply i).sub continuous_const).div_const _).continuousAt).eventually_ne (by simp)
  filter_upwards [p] with y hy
  funext i
  rw [windIn,windOut,roll_unroll (hy i), mul_div_cancel₀ _ (by exact_mod_cast ha.ne'),add_sub_cancel]

omit [Fintype ι] in
lemma windIn_center : windIn x a (fun _ => Complex.I) = x := by
  ext1 i
  simp [windIn,roll]

variable {W : Hall}
theorem high_chart (s : W.Mark) (P : W.Mark → Prop) (h : ∀ᶠ x in 𝓝 s, P x) :
    ∃ (n : ℕ) (g : (Fin n → ℂ) → W.Mark) (d : W.Mark → Fin n → ℂ),
      g (fun _ => Complex.I) = s ∧ d s = (fun _ => Complex.I) ∧ ContinuousAt d s ∧
      (∀ᶠ y in 𝓝 s, g (d y) = y) ∧ ∀ v, High 0 v → Glass g v ∧ P (g v) := by
  obtain ⟨n,t,p,hp,e⟩ := exists_portal s
  let x := view t s
  have loc : ∀ᶠ u in 𝓝 x, Glass p u ∧ P (p u) :=
    hp.glass.eventually.and (hp.glass.cont.eventually (by rwa [e]))
  obtain ⟨a,ha,hab⟩ := Metric.eventually_nhds_iff.mp loc
  refine ⟨n,p ∘ windIn x a,windOut x a ∘ view t,?_,windOut_center x a,
    (windOut_cont x a).comp (continuous_view t).continuousAt,?_,?_⟩
  · rw [Function.comp_apply,windIn_center]; exact e
  · have tar := hp.target
    rw [e] at tar
    filter_upwards [tar,((continuous_view t).tendsto s).eventually (windIn_out x a ha)] with y hy he
    simp only [Function.comp_apply,he,hy]
  · intro v hv
    obtain ⟨f,k⟩ := hab (windIn_mem x a ha hv)
    exact ⟨f.comp (windIn_hol x a hv),k⟩

end AbsoluteHodge.Bridge.Disk.LineSource
