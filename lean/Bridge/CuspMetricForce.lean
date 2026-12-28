module
public import Bridge.CuspMetricPotential
public import Bridge.CuspMetricSquare
public import Bridge.CuspMetricCurvature
import Mathlib.Tactic.Linarith

/-! The negative Hessian controls the differential, up to the fixed
curvature bound. All inequalities are on real tangent vectors. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.Disk.Shore.LogPole
open OAI.NumberTheory.Transcendence Analytic Form Kahler
open scoped ComplexOrder ComplexConjugate
set_option maxHeartbeats 2700000
variable {Y : Type} [TopologicalSpace Y] [Plots Y] [CManifold Y]
    {R ε : ℝ} (P : LogPole Y) (L : LogProfile R ε)
    {n : ℕ} (e : Chart Y (Cn n)) {y} (hy : y ∈ e.target) (w : Cn n)

include hy

theorem remainder_bound {C : ℝ} (hc : 0 ≤ C)
    (h : ‖Ext.eval ![w,J w] (P.Ω.eval e.symm y)‖ ≤ C) :
    (Ext.eval ![w,J w]
      ((P.g L * d (weilForm (P.v L))).eval e.symm y)).re ≤ C := by
  rw [eval_mul,(P.g_degree L).eval_deg_zero (e.symm.smoothAt hy),
    ← Algebra.smul_def,map_smul,smul_eq_mul]
  by_cases z : (P.g L).value (e.symm y) = 0
  · simpa [z] using hc
  have he : (d (weilForm (P.v L))).eval e.symm y = P.Ω.eval e.symm y :=
    (P.curvature_at L z).eval
  rw [he]
  apply (Complex.re_le_norm _).trans
  rw [norm_mul]
  have a := L.range (Real.log (L.h (P.r (e.symm y))))
  rw [P.g_value,Complex.norm_real,Real.norm_of_nonneg a.1]
  exact (mul_le_of_le_one_left (norm_nonneg _) a.2).trans h

theorem force_bound {C : ℝ} (hc : 0 ≤ C)
    (h : ‖Ext.eval ![w,J w] (P.Ω.eval e.symm y)‖ ≤ C) :
    let r := C - (Ext.eval ![w,J w] ((d (P.shift L)).eval e.symm y)).re
    0 ≤ r ∧ ‖Ext.eval ![w] ((d (P.g L)).eval e.symm y)‖^2 ≤ ε * r := by
  obtain ⟨p,hp,hl,he⟩ := P.slope L (e.symm y)
  have eq : (d (P.g L)).eval e.symm y = (p:ℂ) • (P.v L).eval e.symm y :=
    he.eval.trans (eval_smul ..)
  have real : Ext.bar ((P.v L).eval e.symm y) = (P.v L).eval e.symm y := by
    rw [← eval_bar,P.v_real]
  have q := square_slope ((P.v_degree L).eval e.symm y) real w hp hl
  have h' := P.remainder_bound L e hy w hc h
  dsimp only at q ⊢
  rw [shift,d_mul,(P.g_degree L).sign_eq,zpow_zero,one_smul,eval_add,
    eval_mul (d _),eval_weilForm e hy,eq,map_add,Complex.add_re]
  have aux {a b : ℝ} (hb : b ≤ C) : -a ≤ C - (a+b) := by linarith
  exact ⟨q.1.trans (aux h'),q.2.trans (mul_le_mul_of_nonneg_left (aux h') (hp.trans hl))⟩

#print axioms force_bound
end AbsoluteHodge.Bridge.Disk.Shore.LogPole
