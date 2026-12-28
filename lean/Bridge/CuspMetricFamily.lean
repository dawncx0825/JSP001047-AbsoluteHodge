module
public import Bridge.CuspMetricChange
public import Bridge.CuspLogEstimate

/-! Smooth positive representatives in one fixed Betti class. The
bound applies simultaneously to every one of the given divisors. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.Disk.Shore
open OAI.NumberTheory.Transcendence Analytic Form Kahler Betti Module
open TopologicalSpace (MetrizableSpace)
open scoped ComplexOrder
set_option maxHeartbeats 3100000
variable {I : Type*} [Fintype I] {Y : Type} [TopologicalSpace Y] [Plots Y] [CManifold Y]
    [CompactSpace Y] [MetrizableSpace Y] {ρ : KForm Y} {P : I → LogPole Y}
    {R ε : ℝ} (L : LogProfile R ε) {D : I → ℝ}

def halfK (S : KForm Y) : KForm Y := S.scale (((2:ℝ)⁻¹ : ℝ):ℂ)
  (by exact_mod_cast (by norm_num : 0 < (2:ℝ)⁻¹))

def Stronger (S T : KForm Y) : Prop :=
  ∀ {n} (e : Chart Y (Cn n)) {y}, y ∈ e.target → ∀ w : Cn n,
    flat (T.form.eval e.symm y) w w ≤ flat (S.form.eval e.symm y) w w

def SlopeControl (S : KForm Y) (g : I → Form Y) (M : ℝ) : Prop :=
  ∀ (i : I) {n} (e : Chart Y (Cn n)) {y}, y ∈ e.target → ∀ w : Cn n,
    ‖Ext.eval ![w] ((d (g i)).eval e.symm y)‖^2 ≤ M * (flat (S.form.eval e.symm y) w w).re

theorem metric_family [DrCmp] (he : 0 ≤ ε) (hD : ∀ i, 0 ≤ D i) (hc : CurvControl ρ P D) :
    ∃ S : KForm Y, S.betti = ρ.betti ∧ Stronger S (halfK ρ) ∧
      SlopeControl S (fun i => (P i).g L) (ε * allowance D) := by
  let S : KForm Y :=
    { form := modified ρ P L D
      closed := by rw [modified,map_sub,ρ.closed,d_d,sub_zero]
      positive := fun {_} e {_} hy => modified_pos L he hD hc e hy }
  refine ⟨S,?_,?_,?_⟩
  · rw [S.betti_eq,ρ.betti_eq]
    change drIso Y 2 (cls 2 (ρ.form - d (correction P L D))) = _
    rw [cls_sub _ ρ.closed (d_d _),cls_d,sub_zero]
  · intro n e y hy w
    have q := (modified_estimate L he hD hc e hy w).1
    rw [flat_re ((halfK ρ).positive e hy),flat_re (S.positive e hy)]
    apply Complex.real_le_real.mpr
    change (flat (((((2:ℝ)⁻¹ : ℝ):ℂ) • ρ.form).eval e.symm y) w w).re ≤ _
    rw [Form.eval_smul,flat_apply,map_smul,smul_eq_mul,Complex.re_ofReal_mul,← flat_apply]
    exact q
  · intro i n e y hy w
    exact (modified_estimate L he hD hc e hy w).2 i

#print axioms metric_family
end AbsoluteHodge.Bridge.Disk.Shore
