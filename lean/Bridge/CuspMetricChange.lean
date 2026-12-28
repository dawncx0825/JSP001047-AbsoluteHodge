module
public import Bridge.CuspMetricBudget
public import Bridge.CuspMetricForce

/-! The averaged cutoff Hessian is a global exact correction with
controlled loss of positivity. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.Disk.Shore
open OAI.NumberTheory.Transcendence Analytic Form Kahler
open scoped ComplexOrder ComplexConjugate
set_option maxHeartbeats 3100000
variable {I : Type*} [Fintype I] {Y : Type} [TopologicalSpace Y] [Plots Y] [CManifold Y]
    (ρ : KForm Y) (P : I → LogPole Y) {R ε : ℝ} (L : LogProfile R ε) (D : I → ℝ)

def correction : Form Y := (((allowance D)⁻¹ : ℝ) : ℂ) • ∑ i, (P i).shift L

def modified : Form Y := ρ.form - d (correction P L D)

theorem modified_deg : (modified ρ P L D).HasDeg 2 := by
  rw [modified,correction]
  have h : (∑ i, (P i).shift L).HasDeg 1 := hasDeg_sum fun i _ => (P i).shift_deg L
  exact ρ.deg.sub (h.smul _).d

theorem modified_real : bar (modified ρ P L D) = modified ρ P L D := by
  rw [modified,correction,map_sub,ρ.real,← d_bar,bar_smul,Complex.conj_ofReal,map_sum]
  simp only [LogPole.shift_real]

theorem modified_weil : weilForm (modified ρ P L D) = modified ρ P L D := by
  have h : (d (correction P L D)).HasType 1 1 := by
    rw [correction,map_smul,map_sum]
    exact (hasType_sum fun i _ => (P i).shift_type L).smul _
  rw [modified,map_sub,ρ.weil_eq,weil_twist,h.weil_eq,sub_self,zpow_zero,one_smul]

def CurvControl : Prop := ∀ (i : I) {n : ℕ} (e : Chart Y (Cn n)) {y}, y ∈ e.target →
    ∀ w : Cn n, ‖Ext.eval ![w,J w] ((P i).Ω.eval e.symm y)‖ ≤
      D i * (flat (ρ.form.eval e.symm y) w w).re

variable {ρ P D} (he : 0 ≤ ε) (hD : ∀ i, 0 ≤ D i) (hc : CurvControl ρ P D)
include he hD hc

theorem modified_estimate {n : ℕ} (e : Chart Y (Cn n)) {y} (hy : y ∈ e.target)
    (w : Cn n) :
    let t := (flat ((modified ρ P L D).eval e.symm y) w w).re
    (2:ℝ)⁻¹ * (flat (ρ.form.eval e.symm y) w w).re ≤ t ∧
      ∀ i, ‖Ext.eval ![w] ((d ((P i).g L)).eval e.symm y)‖^2 ≤ (ε * allowance D) * t := by
  let a := (flat (ρ.form.eval e.symm y) w w).re
  let b := fun i => (Ext.eval ![w,J w] ((d ((P i).shift L)).eval e.symm y)).re
  have ha : 0 ≤ a := (flat_nonneg (ρ.positive e hy) w).1
  have hb (i) := (P i).force_bound L e hy w (mul_nonneg (hD i) ha) (hc i e hy w)
  have q := absorb_budget hD (b := b) ha fun i => (hb i).1
  have eq : (flat ((modified ρ P L D).eval e.symm y) w w).re =
      a - (allowance D)⁻¹ * ∑ i, b i := by
    rw [modified,correction,map_smul,map_sum,eval_sub,eval_smul,eval_sum,
      flat_apply,map_sub,map_smul,smul_eq_mul,map_sum,Complex.sub_re,
      Complex.re_ofReal_mul,Complex.re_sum]
    unfold a b
    rw [flat_apply]
  dsimp only
  rw [eq]
  refine ⟨q.1,fun i => (hb i).2.trans ?_⟩
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (q.2 i) he

theorem modified_pos {n : ℕ} (e : Chart Y (Cn n)) {y} (hy : y ∈ e.target) :
    Positive ((modified ρ P L D).eval e.symm y) := by
  have real : Ext.bar ((modified ρ P L D).eval e.symm y) =
      (modified ρ P L D).eval e.symm y := by rw [← eval_bar,modified_real]
  refine ⟨(modified_deg ρ P L D).eval _ _,real,?_,?_⟩
  · rw [← eval_weilForm e hy,modified_weil]
  intro w hw
  have ht := (modified_estimate L he hD hc e hy w).1
  rw [flat_apply ((modified ρ P L D).eval e.symm y)] at ht
  exact ⟨(mul_pos (by norm_num : 0 < (2:ℝ)⁻¹)
    ((ρ.positive e hy).flat_pos w hw).1).trans_le ht,
    (Complex.conj_eq_iff_im.mp (by rw [← Ext.eval_bar,real])).symm⟩

#print axioms modified_estimate
#print axioms modified_pos
end AbsoluteHodge.Bridge.Disk.Shore
