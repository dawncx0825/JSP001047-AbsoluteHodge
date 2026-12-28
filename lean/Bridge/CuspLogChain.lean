module
public import Bridge.CuspLogPole
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-! The real logarithmic chain rule in the upstream plot-based
de Rham calculus, including the derivative on arbitrary smooth plots. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.Disk.Shore
open OAI.NumberTheory.Transcendence Analytic Form
open TopologicalSpace (Opens)
open Filter Topology
open scoped ContDiff
set_option maxHeartbeats 2200000
variable {X : Type} [TopologicalSpace X] [Plots X]
    {r : X → ℝ} (sr : ∀ x, SmoothAt r x) (pos : ∀ x, 0 < r x)
    {f : ℝ → ℝ} (sf : ContDiff ℝ ∞ f)

theorem smooth_scalar (f : ℝ → ℝ) (sf : ContDiff ℝ ∞ f) (x : ℝ) : SmoothAt f x :=
  smoothAt_iff.mpr (Eventually.of_forall fun _ => sf.contDiffAt)

theorem smooth_log_real {x : ℝ} (h : 0 < x) : SmoothAt Real.log x :=
  smoothAt_iff.mpr ((eventually_ne_nhds h.ne').mono fun _ he => Real.contDiffAt_log.mpr he)

include sr pos sf in
theorem smooth_log_comp (x : X) :
    SmoothAt (fun y => (f (Real.log (r y)) : ℂ)) x :=
  ((smooth_scalar f sf _).comp ((smooth_log_real (pos x)).comp (sr x))).ofReal

def logScalar : Form X :=
  ofFun (fun y => (f (Real.log (r y)) : ℂ)) (fun x _ => smooth_log_comp sr pos sf x)

def logDifferential : Form X :=
  dlog (fun y => (r y : ℂ)) (fun x _ => (sr x).ofReal)
    (fun x _ => Complex.ofReal_ne_zero.mpr (pos x).ne')

theorem log_chain (x : X) :
    (d (logScalar sr pos sf)).EqAt
      (Complex.ofReal (deriv f (Real.log (r x))) • logDifferential sr pos) x := by
  rintro n q t rfl hq
  let a := r ∘ q
  have ha : HasFDerivAt a (fderiv ℝ a t) t :=
    ((sr (q t)).comp hq).differentiableAt.hasFDerivAt
  have hd : HasDerivAt (f ∘ Real.log) (deriv f (Real.log (a t)) * (a t)⁻¹) (a t) :=
    (sf.differentiable (by simp) _).hasDerivAt.comp _ (Real.hasDerivAt_log (pos _).ne')
  have e :
      fderiv ℝ ((fun y => (f (Real.log (r y)) : ℂ)) ∘ q) t =
        Complex.ofReal (deriv f (Real.log (r (q t)))) •
        ((r (q t) : ℂ)⁻¹ • fderiv ℝ ((fun y => (r y : ℂ)) ∘ q) t) := by
    have l := (Complex.ofRealCLM.hasFDerivAt.comp t (hd.comp_hasFDerivAt t ha)).fderiv
    have u := (Complex.ofRealCLM.hasFDerivAt.comp t ha).fderiv
    refine l.trans ?_
    erw [u]
    ext v
    simp [Complex.real_smul,a,mul_assoc]
  unfold logScalar logDifferential
  erw [eval_d_ofFun (Tests.top hq),eval_smul,eval_dlog _ _ (Tests.top hq),e,
    map_smul,map_smul]

#print axioms log_chain
end AbsoluteHodge.Bridge.Disk.Shore
