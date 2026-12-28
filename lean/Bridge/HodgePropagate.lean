module
public import Mathlib.Analysis.Analytic.Uniqueness
public import Mathlib.Analysis.Analytic.Constructions
public import Mathlib.Analysis.Analytic.Inverse
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Convex.Basic

/-! Analytic equations for membership in a varying filtration.
We extend the two complementary projections, and correct their sum by its inverse. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.Disk
open Filter Topology Module

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {F G : ℂ → Submodule ℝ E} {z : ℂ}

def Extends (H : ℂ → Submodule ℝ E) (a : ℂ) : Prop :=
  ∀ v ∈ H a, ∃ f : ℂ → E, f a = v ∧ AnalyticAt ℝ f a ∧ ∀ᶠ w in 𝓝 a, f w ∈ H w

theorem Extends.operator (h : Extends F z) (P : E →ₗ[ℝ] E) (hp : ∀ v, P v ∈ F z) :
    ∃ A : ℂ → E →L[ℝ] E, A z = P.toContinuousLinearMap ∧ AnalyticAt ℝ A z ∧
      ∀ᶠ w in 𝓝 z, ∀ v, A w v ∈ F w := by
  let b := finBasis ℝ E
  choose f e hf hF using fun i => h _ (hp (b i))
  let L : (Fin (finrank ℝ E) → E) →ₗ[ℝ] E →L[ℝ] E :=
    (LinearMap.toContinuousLinearMap.toLinearMap.comp (b.constr ℝ).toLinearMap)
  refine ⟨fun w => L (fun i => f i w), ?_, ?_, ?_⟩
  · apply congrArg LinearMap.toContinuousLinearMap
    exact b.ext fun i => (b.constr_basis ℝ _ i).trans (e i)
  · exact (L.toContinuousLinearMap.analyticAt _).comp (analyticAt_pi_iff.mpr hf)
  · filter_upwards [eventually_all.mpr hF] with w hw v
    change (b.constr ℝ (fun i => f i w)) v ∈ F w
    rw [Basis.constr_apply_fintype]
    exact (F w).sum_mem fun i _ => (F w).smul_mem _ (hw i)

theorem equation (h : ∀ᶠ w in 𝓝 z, IsCompl (F w) (G w))
    (hf : Extends F z) (hg : Extends G z) (v : E) :
    ∃ f : ℂ → E, AnalyticAt ℝ f z ∧ ∀ᶠ w in 𝓝 z, (v ∈ F w ↔ f w = 0) := by
  let := FiniteDimensional.complete ℝ E
  have c := h.self_of_nhds
  obtain ⟨A,ea,ha,ma⟩ := hf.operator _ (Submodule.projection_apply_mem c)
  obtain ⟨B,eb,hb,mb⟩ := hg.operator _ (Submodule.projection_apply_mem c.symm)
  let D := fun w => A w + B w
  have one : D z = 1 := by
    unfold D
    rw [ea, eb, ← map_add, Submodule.projection_add_projection_eq_id]
    rfl
  have hd : AnalyticAt ℝ D z := ha.add hb
  have hi : AnalyticAt ℝ (fun w => Ring.inverse (D w)) z :=
    (analyticAt_inverse (𝕜 := ℝ) (1 : (E →L[ℝ] E)ˣ)).comp_of_eq hd one
  refine ⟨fun w => (B w * Ring.inverse (D w)) v,
    ((ContinuousLinearMap.apply ℝ E v).analyticAt _).comp (hb.mul hi), ?_⟩
  have units : ∀ᶠ w in 𝓝 z, IsUnit (D w) :=
    hd.continuousAt.eventually (Units.isOpen.eventually_mem (show IsUnit (D z) by rw [one]; exact isUnit_one))
  filter_upwards [units,ma,mb,h] with w hw aw bw cw
  let x := Ring.inverse (D w) v
  have e : A w x + B w x = v := congrArg (fun l : E →L[ℝ] E => l v) (Ring.mul_inverse_cancel _ hw)
  change v ∈ F w ↔ B w x = 0
  constructor
  · intro hv
    exact Submodule.disjoint_def.mp cw.symm.disjoint _ (bw x)
      (show B w x ∈ F w from (eq_sub_of_add_eq' e).symm ▸ (F w).sub_mem hv (aw x))
  · intro hzero
    rw [← e,hzero,add_zero]
    exact aw x

theorem stable {P : ℂ → Prop}
    (hf : ∃ f : ℂ → E, AnalyticAt ℝ f z ∧ ∀ᶠ w in 𝓝 z, (P w ↔ f w = 0)) :
    ∀ᶠ w in 𝓝 z, ((∀ᶠ t in 𝓝 w, P t) ↔ ∀ᶠ t in 𝓝 z, P t) := by
  let := FiniteDimensional.complete ℝ E
  obtain ⟨f,hf,he⟩ := hf
  obtain ⟨r,hr,h⟩ := Metric.mem_nhds_iff.mp (hf.eventually_analyticAt.and he)
  let D := Metric.ball z r
  have hd : AnalyticOnNhd ℝ f D := fun _ hu => (h hu).1
  have test (a : ℂ) (ha : a ∈ D) : (∀ᶠ t in 𝓝 a, P t) ↔ Set.EqOn f 0 D := by
    constructor
    · intro hp
      apply hd.eqOn_zero_of_preconnected_of_eventuallyEq_zero (convex_ball _ _).isPreconnected ha
      filter_upwards [Metric.isOpen_ball.mem_nhds ha,hp] with t ht ht'
      exact (h ht).2.mp ht'
    · intro eq
      filter_upwards [Metric.isOpen_ball.mem_nhds ha] with t ht
      exact (h ht).2.mpr (eq ht)
  have hz : z ∈ D := Metric.mem_ball_self hr
  filter_upwards [Metric.isOpen_ball.mem_nhds hz] with w hw
  exact (test w hw).trans (test z hz).symm

end AbsoluteHodge.Bridge.Disk
