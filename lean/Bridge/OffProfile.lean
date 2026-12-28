module
public import Bridge.CuspLogProfile

/-! Prescribe both radii of a smooth logarithmic cutoff with derivative
bounded by C/y. The two exponents may be chosen independently. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.Disk.Shore
open Real Filter Topology Set
open scoped ContDiff
set_option maxHeartbeats 1500000

theorem profile_of_ramp {R ε a : ℝ} (hR : 0 < R) (pa : 0 < a) (ha : a < R)
    {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (rg : ∀ x, f x ∈ Icc (0:ℝ) 1)
    (lo : ∀ x, x ≤ log (a+a) → f x = 0) (hi : ∀ x, log R ≤ x → f x = 1)
    (slope : ∀ x, deriv f x ∈ Icc (0:ℝ) ε) :
    ∃ L : LogProfile R ε, L.δ = a := by
  let h := fun x => x + a * (1-smoothTransition (x/a))
  have hp (x) (hx : 0 ≤ x) : 0 < h x := by
    rcases hx.eq_or_lt with e|l
    · subst x
      simpa [h,smoothTransition.zero_of_nonpos] using pa
    · exact add_pos_of_pos_of_nonneg l
        (mul_nonneg pa.le (sub_nonneg.mpr (smoothTransition.le_one _)))
  have eq (x) (hx : a < x) : h x = x := by
    unfold h
    rw [smoothTransition.one_of_one_le ((one_le_div pa).mpr hx.le),sub_self,mul_zero,add_zero]
  have sm : ContDiff ℝ ∞ h := contDiff_id.add (contDiff_const.mul
    (contDiff_const.sub (smoothTransition.contDiff.comp (contDiff_id.div_const a))))
  refine ⟨⟨h,f,a,pa,sm,hf,hp,eq,?_,?_,rg,slope⟩,rfl⟩
  · intro x hx
    rw [eq _ (ha.trans_le hx)]
    exact hi _ (Real.log_le_log hR hx)
  · intro x hx hxa
    refine lo _ ((Real.log_le_iff_le_exp (hp x hx)).mpr ?_)
    rw [exp_log (by positivity : 0 < a+a)]
    exact add_le_add hxa (mul_le_of_le_one_right pa.le
      (sub_le_self _ (smoothTransition.nonneg _)))

theorem profile_exponential {a c : ℝ} (h : a < c) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ y : ℝ in atTop,
      ∃ L : LogProfile (exp (-a*y)) (C/y), L.δ = exp (-c*y) := by
  obtain ⟨D,hD,u⟩ := ramp_deriv_bound
  let b := (c-a)/2
  have hb : 0 < b := by unfold b; linarith
  refine ⟨D/b,div_pos hD hb,?_⟩
  filter_upwards [eventually_gt_atTop (0:ℝ),eventually_gt_atTop (log 2 / b)] with y py ly
  let t := log (exp (-c*y) + exp (-c*y))
  let l := b*y
  have hl : 0 < l := mul_pos hb py
  have gap : t + l ≤ log (exp (-a*y)) := by
    unfold t l
    rw [← two_mul,log_mul (by norm_num) (exp_pos _).ne',log_exp,log_exp]
    have e : log 2 < y*b := (div_lt_iff₀ hb).mp ly
    unfold b at *
    linarith
  have lt : exp (-c*y) < exp (-a*y) :=
    exp_lt_exp.mpr (mul_lt_mul_of_pos_right (neg_lt_neg h) py)
  let f := fun x => smoothTransition ((x-t)/l)
  have hs : ContDiff ℝ ∞ smoothTransition := smoothTransition.contDiff
  refine profile_of_ramp (f := f) (exp_pos _) (exp_pos _) lt (hs.comp (by fun_prop))
    (fun x => ⟨smoothTransition.nonneg _,smoothTransition.le_one _⟩)
    (fun x hx => smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg
      (sub_nonpos.mpr hx) hl.le))
    (fun x hx => smoothTransition.one_of_one_le ((one_le_div hl).mpr (by linarith))) ?_
  intro x
  have e : HasDerivAt f (deriv smoothTransition ((x-t)/l) * (1/l)) x :=
    (hs.differentiable (by simp) _).hasDerivAt.comp x
      (((hasDerivAt_id' x).sub_const t).div_const _)
  rw [e.deriv,← mul_div_assoc,mul_one,show D / b / y = D / l by unfold l; simp only [div_eq_mul_inv,mul_inv,mul_assoc]]
  exact ⟨div_nonneg (ramp_deriv_nonneg _) hl.le,div_le_div_of_nonneg_right (u _) hl.le⟩

#print axioms profile_exponential
end AbsoluteHodge.Bridge.Disk.Shore
