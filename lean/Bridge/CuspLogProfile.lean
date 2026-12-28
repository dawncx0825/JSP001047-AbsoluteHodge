module
public import Bridge.CuspLogRamp
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-! A regularized defining function h and a slow ramp f. The cutoff
g = f(log h) vanishes near the zero locus and is one beyond the
chosen outer radius. Crucially h agrees with the original defining
function on an open neighborhood of every point where g is nonzero. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.Disk.Shore
open Real Filter Topology Set
open scoped ContDiff
set_option maxHeartbeats 2100000

structure LogProfile (R ε : ℝ) where
  h : ℝ → ℝ
  f : ℝ → ℝ
  δ : ℝ
  small : 0 < δ
  smooth_h : ContDiff ℝ ∞ h
  smooth_f : ContDiff ℝ ∞ f
  pos : ∀ x, 0 ≤ x → 0 < h x
  outside : ∀ x, δ < x → h x = x
  high : ∀ x, R ≤ x → f (log (h x)) = 1
  low : ∀ x, 0 ≤ x → x ≤ δ → f (log (h x)) = 0
  range : ∀ x, f x ∈ Icc (0:ℝ) 1
  deriv_range : ∀ x, deriv f x ∈ Icc (0:ℝ) ε

theorem profile_exists {R ε : ℝ} (hR : 0 < R) (he : 0 < ε) : Nonempty (LogProfile R ε) := by
  obtain ⟨t,f,ht,hf,rg,lo,hi,slope⟩ := slow_ramp he (log R)
  let a := exp t / 2
  have pa : 0 < a := by unfold a; positivity
  have h1 : a+a = exp t := add_halves _
  have ha : a < R := (show a < a+a from lt_add_of_pos_right _ pa).trans
    (h1.trans_lt ((Real.lt_log_iff_exp_lt hR).mp ht))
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
  refine ⟨⟨h,f,a,pa,sm,hf,hp,eq,?_,?_,rg,slope⟩⟩
  · intro x hx
    rw [eq _ (ha.trans_le hx)]
    exact hi _ (Real.log_le_log hR hx)
  · intro x hx hxa
    refine lo _ ((Real.log_le_iff_le_exp (hp x hx)).mpr ?_)
    rw [← h1]
    exact add_le_add hxa (mul_le_of_le_one_right pa.le
      (sub_le_self _ (smoothTransition.nonneg _)))

#print axioms profile_exists
end AbsoluteHodge.Bridge.Disk.Shore
