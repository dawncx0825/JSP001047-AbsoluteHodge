module
public import Bridge.CuspLogCut
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! The regularized scalar ramp has a global smooth potential. Its
complex Hessian has bidegree (1,1) and is exact. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.Disk.Shore
open OAI.NumberTheory.Transcendence Analytic Form Kahler
open TopologicalSpace (Opens)
open scoped ContDiff
set_option maxHeartbeats 2500000
variable {X : Type} [TopologicalSpace X] [Plots X] [CManifold X] {R ε : ℝ}

theorem antiderivative {f : ℝ → ℝ} (h : ContDiff ℝ ∞ f) :
    ∃ g : ℝ → ℝ, ContDiff ℝ ∞ g ∧ deriv g = f := by
  let g := fun y => ∫ x in (0:ℝ)..y, f x
  have hg (y : ℝ) : HasDerivAt g (f y) y :=
    intervalIntegral.integral_hasDerivAt_right (h.continuous.intervalIntegrable _ _)
      h.continuous.aestronglyMeasurable.stronglyMeasurableAtFilter h.continuous.continuousAt
  have d : deriv g = f := funext fun x => (hg x).deriv
  exact ⟨g,contDiff_infty_iff_deriv.mpr ⟨fun y => (hg y).differentiableAt,d.symm ▸ h⟩,d⟩

theorem hessian_type {a : Form X} (ha : a.HasDeg 0) :
    (d (weilForm (d a))).HasType 1 1 := by
  have ht := ha.type_zero
  rw [← del_add_dbar a,weil_twist,map_add,ht.del.weil_eq,ht.dbar.weil_eq,
    map_add,map_smul,map_smul,← del_add_dbar (del a),← del_add_dbar (dbar a),
    del_del,dbar_dbar,zero_add (dbar (del a)),add_zero (del (dbar a))]
  exact (ht.del.dbar.smul _).add (ht.dbar.del.smul _)

namespace LogPole
variable (P : LogPole X) (L : LogProfile R ε)

theorem potential : ∃ a : Form X, a.HasDeg 0 ∧ d a = P.g L * P.v L := by
  obtain ⟨f,hf,df⟩ := antiderivative L.smooth_f
  refine ⟨logScalar (P.reg L) (P.positive L) hf,?_,?_⟩
  · exact hasDeg_ofFun (U := ⊤)
      (f := fun y => (f (Real.log (L.h (P.r y))) : ℂ))
      (fun z _ => smooth_log_comp (P.reg L) (P.positive L) hf z)
  refine ext_of_eqAt fun x _ => ?_
  have c := log_chain (P.reg L) (P.positive L) hf x
  rw [df] at c
  apply c.trans
  rintro n q y rfl hq
  rw [eval_smul,eval_mul,(P.g_degree L).eval_deg_zero hq,← Algebra.smul_def,P.g_value]
  rfl

def shift := P.g L * weilForm (P.v L)

theorem shift_deg : (P.shift L).HasDeg 1 := by
  rw [shift,weil_twist]
  exact (P.g_degree L).mul ((P.v_degree L).twist _ _)

theorem shift_real : bar (P.shift L) = P.shift L := by
  rw [shift,map_mul,P.g_real,← weilForm_bar,P.v_real]

theorem shift_type : (d (P.shift L)).HasType 1 1 := by
  obtain ⟨a,da,e⟩ := P.potential L
  have q := hessian_type da
  rw [e,weil_twist,map_mul,(P.g_degree L).type_zero.weil_eq,sub_self,zpow_zero,one_smul] at q
  rw [shift,weil_twist]
  exact q

#print axioms shift_type
end LogPole
end AbsoluteHodge.Bridge.Disk.Shore
