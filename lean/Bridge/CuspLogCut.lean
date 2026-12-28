module
public import Bridge.CuspLogProfile
public import Bridge.CuspLogChain

/-! Actual smooth forms from a regularized logarithmic cutoff. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.Disk.Shore
open OAI.NumberTheory.Transcendence Analytic Form
open TopologicalSpace (Opens)
open Set Filter Topology
open scoped ComplexOrder ComplexConjugate
set_option maxHeartbeats 2400000
variable {X : Type} [TopologicalSpace X] [Plots X] [CManifold X]

theorem logCurv_congr {U : Opens X} {f g : X → ℂ}
    (h : SmoothOn f U) (a : ∀ x ∈ U, f x ≠ 0)
    (k : SmoothOn g U) (b : ∀ x ∈ U, g x ≠ 0) (e : EqOn f g U) :
    logCurv f h a = logCurv g k b := by
  have q : dlog f h a = dlog g k b := by
    rw [dlog_eq_iff,(ofFun_inj (hf := h) (hf' := k)).mpr e,mul_dlog]
  rw [logCurv,logCurv,q]

namespace LogPole
variable {R ε : ℝ} (P : LogPole X) (L : LogProfile R ε)

theorem real_smooth (x : X) : SmoothAt P.r x := (P.sm x).re

theorem continuous : Continuous P.r :=
  continuous_iff_continuousAt.mpr fun x => (P.real_smooth x).continuousAt

theorem reg (x : X) : SmoothAt (L.h ∘ P.r) x :=
  (smooth_scalar L.h L.smooth_h _).comp (P.real_smooth x)

theorem positive (x : X) : 0 < (L.h ∘ P.r) x := L.pos _ (P.nn x)

def g := logScalar (P.reg L) (P.positive L) L.smooth_f
def v := logDifferential (P.reg L) (P.positive L)

theorem g_value (x) : (P.g L).value x = (L.f (Real.log (L.h (P.r x))) : ℂ) :=
  value_ofFun (f := fun y => (L.f (Real.log (L.h (P.r y))) : ℂ)) (hf := fun z _ => smooth_log_comp (P.reg L) (P.positive L) L.smooth_f z) (show x ∈ (⊤ : Opens X) from trivial)

theorem g_degree : (P.g L).HasDeg 0 :=
  hasDeg_ofFun (U := ⊤) (f := fun y => (L.f (Real.log (L.h (P.r y))) : ℂ)) (fun z _ => smooth_log_comp (P.reg L) (P.positive L) L.smooth_f z)
theorem v_degree : (P.v L).HasDeg 1 :=
  hasDeg_dlog (U := ⊤) (f := fun y => (L.h (P.r y) : ℂ)) (fun z _ => (P.reg L z).ofReal)
    (fun z _ => Complex.ofReal_ne_zero.mpr (P.positive L z).ne')

theorem g_real : bar (P.g L) = P.g L := by
  apply (P.g_degree L).bar.ext (P.g_degree L)
  intro x _
  rw [value_bar,g_value,Complex.conj_ofReal]

theorem v_real : bar (P.v L) = P.v L := by
  unfold v logDifferential
  erw [bar_dlog]
  simp

theorem g_range (x) : 0 ≤ (P.g L).value x ∧ (P.g L).value x ≤ 1 := by
  rw [g_value]
  have h := L.range (Real.log (L.h (P.r x)))
  exact ⟨by exact_mod_cast h.1,by exact_mod_cast h.2⟩

theorem slope (x : X) :
    ∃ p : ℝ, 0 ≤ p ∧ p ≤ ε ∧ (d (P.g L)).EqAt ((p : ℂ) • P.v L) x :=
  ⟨_,(L.deriv_range _).1,(L.deriv_range _).2,
    log_chain (P.reg L) (P.positive L) L.smooth_f x⟩

theorem g_support {x} (h : P.r x ≤ L.δ) : (P.g L).ZeroAt x := by
  rw [ZeroAt,(P.g_degree L).eqAt_iff (hasDeg_zero _),g_value,L.low _ (P.nn x) h,
    Complex.ofReal_zero,value_zero]

theorem g_outer {x} (h : R ≤ P.r x) : (P.g L).EqAt (1 : Form X) x := by
  rw [(P.g_degree L).eqAt_iff hasDeg_one,g_value,L.high _ h,Complex.ofReal_one,value_one (show x ∈ (⊤ : Opens X) from trivial)]

theorem curvature_at {x} (h : (P.g L).value x ≠ 0) :
    (d (Kahler.weilForm (P.v L))).EqAt P.Ω x := by
  have hx : L.δ < P.r x := by
    by_contra! le
    exact h (by rw [g_value,L.low _ (P.nn x) le,Complex.ofReal_zero])
  let V : Opens X := ⟨{z | L.δ < P.r z},isOpen_lt continuous_const P.continuous⟩
  have sub : V ≤ P.U := fun z hz => (P.open_iff z).mpr (L.small.trans hz).ne'
  rw [weil_twist]
  refine (restr_eq_restr (le_top : V ≤ ⊤) (le_top : V ≤ ⊤)).mp ?_ x hx
  erw [show (le_top : V ≤ ⊤) = sub.trans (le_top : P.U ≤ ⊤) by rfl,
    ← restr_restr sub (le_top : P.U ≤ ⊤) P.Ω,P.curv,logCurv_restr]
  erw [logCurv_restr]
  exact logCurv_congr _ _ _ _ (fun z hz => congrArg Complex.ofReal (L.outside _ hz))
  exact fun z _ => Complex.ofReal_ne_zero.mpr (P.positive L z).ne'

#print axioms curvature_at
#print axioms slope
end LogPole
end AbsoluteHodge.Bridge.Disk.Shore
