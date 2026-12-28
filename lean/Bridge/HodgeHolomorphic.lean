module
public import Bridge.HodgePropagate
public import Mathlib.Analysis.Analytic.IsolatedZeros

/-! Local complex analytic equations for a moving Hodge filtration.
The opposed summand need only vary continuously. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.Disk
open Filter Topology Module

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  {F G : ℂ → Submodule ℂ E} {z : ℂ}

def HolExtends (H : ℂ → Submodule ℂ E) (a : ℂ) : Prop :=
  ∀ v ∈ H a, ∃ f : ℂ → E, f a = v ∧ AnalyticAt ℂ f a ∧ ∀ᶠ w in 𝓝 a, f w ∈ H w

theorem HolExtends.operator (h : HolExtends F z) (P : E →ₗ[ℂ] E) (hp : ∀ v, P v ∈ F z) :
    ∃ A : ℂ → E →L[ℂ] E, A z = P.toContinuousLinearMap ∧ AnalyticAt ℂ A z ∧
      ∀ᶠ w in 𝓝 z, ∀ v, A w v ∈ F w := by
  let b := finBasis ℂ E
  choose f e hf hF using fun i => h _ (hp (b i))
  let L : (Fin (finrank ℂ E) → E) →ₗ[ℂ] E →L[ℂ] E :=
    (LinearMap.toContinuousLinearMap.toLinearMap.comp (b.constr ℂ).toLinearMap)
  refine ⟨fun w => L (fun i => f i w), ?_, ?_, ?_⟩
  · apply congrArg LinearMap.toContinuousLinearMap
    exact b.ext fun i => (b.constr_basis ℂ _ i).trans (e i)
  · exact (L.toContinuousLinearMap.analyticAt _).comp (analyticAt_pi_iff.mpr hf)
  · filter_upwards [eventually_all.mpr hF] with w hw v
    change (b.constr ℂ (fun i => f i w)) v ∈ F w
    rw [Basis.constr_apply_fintype]
    exact (F w).sum_mem fun i _ => (F w).smul_mem _ (hw i)

def ContExtends (H : ℂ → Submodule ℂ E) (a : ℂ) : Prop :=
  ∀ v ∈ H a, ∃ f : ℂ → E, f a = v ∧ ContinuousAt f a ∧ ∀ᶠ w in 𝓝 a, f w ∈ H w

theorem ContExtends.operator (h : ContExtends F z) (P : E →ₗ[ℂ] E) (hp : ∀ v, P v ∈ F z) :
    ∃ A : ℂ → E →L[ℂ] E, A z = P.toContinuousLinearMap ∧ ContinuousAt A z ∧
      ∀ᶠ w in 𝓝 z, ∀ v, A w v ∈ F w := by
  let b := finBasis ℂ E
  choose f e hf hF using fun i => h _ (hp (b i))
  let L : (Fin (finrank ℂ E) → E) →ₗ[ℂ] E →L[ℂ] E :=
    (LinearMap.toContinuousLinearMap.toLinearMap.comp (b.constr ℂ).toLinearMap)
  refine ⟨fun w => L (fun i => f i w), ?_, ?_, ?_⟩
  · apply congrArg LinearMap.toContinuousLinearMap
    exact b.ext fun i => (b.constr_basis ℂ _ i).trans (e i)
  · exact L.toContinuousLinearMap.continuous.continuousAt.comp (continuousAt_pi.mpr hf)
  · filter_upwards [eventually_all.mpr hF] with w hw v
    change (b.constr ℂ (fun i => f i w)) v ∈ F w
    rw [Basis.constr_apply_fintype]
    exact (F w).sum_mem fun i _ => (F w).smul_mem _ (hw i)

theorem holomorphic_equation (h : ∀ᶠ w in 𝓝 z, IsCompl (F w) (G w))
    (hf : HolExtends F z) (hg : ContExtends G z) (v : E) :
    ∃ f : ℂ → E, AnalyticAt ℂ f z ∧ ∀ᶠ w in 𝓝 z, (v ∈ F w ↔ f w = 0) := by
  let := FiniteDimensional.complete ℂ E
  have c := h.self_of_nhds
  let P := ((F z).projection (G z) c).toContinuousLinearMap
  let Q := ((G z).projection (F z) c.symm).toContinuousLinearMap
  have pp (x : E) : P (P x) = P x :=
    Submodule.projection_apply_left c ⟨P x, Submodule.projection_apply_mem c x⟩
  have qp (x : E) : Q (P x) = 0 :=
    Submodule.projection_apply_right c.symm ⟨P x, Submodule.projection_apply_mem c x⟩
  have one : P * P + Q = 1 := by
    have e : P * P = P := ContinuousLinearMap.ext pp
    rw [e]
    unfold P Q
    rw [← map_add, Submodule.projection_add_projection_eq_id]
    rfl
  obtain ⟨A,ea,ha,ma⟩ := hf.operator _ (Submodule.projection_apply_mem c)
  obtain ⟨B,eb,hb,mb⟩ := hg.operator _ (Submodule.projection_apply_mem c.symm)
  let D := fun w => A w * P + B w
  let H := fun w => A w * P + Q
  have hd : ContinuousAt D z := (ha.continuousAt.mul continuousAt_const).add hb
  have hh : AnalyticAt ℂ H z := (ha.mul analyticAt_const).add analyticAt_const
  have h1 : H z = 1 := by unfold H; rw [ea]; exact one
  have d1 : D z = 1 := by unfold D; rw [ea,eb]; exact one
  have hi : AnalyticAt ℂ (fun w => Ring.inverse (H w)) z :=
    (analyticAt_inverse (𝕜 := ℂ) (1 : (E →L[ℂ] E)ˣ)).comp_of_eq hh h1
  refine ⟨fun w => Q (Ring.inverse (H w) v),
    (Q.analyticAt _).comp (((ContinuousLinearMap.apply ℂ E v).analyticAt _).comp hi), ?_⟩
  have uh : ∀ᶠ w in 𝓝 z, IsUnit (H w) :=
    hh.continuousAt.eventually (Units.isOpen.eventually_mem (by rw [h1]; exact isUnit_one))
  have ud : ∀ᶠ w in 𝓝 z, IsUnit (D w) :=
    hd.eventually (Units.isOpen.eventually_mem (by rw [d1]; exact isUnit_one))
  filter_upwards [uh,ud,ma,mb,h] with w hw dw aw bw cw
  constructor
  · intro hv
    let x := Ring.inverse (D w) v
    have e : A w (P x) + B w x = v :=
      congrArg (fun l : E →L[ℂ] E => l v) (Ring.mul_inverse_cancel _ dw)
    have b : B w x = 0 := Submodule.disjoint_def.mp cw.symm.disjoint _ (bw x)
      (show B w x ∈ F w from (eq_sub_of_add_eq' e).symm ▸ (F w).sub_mem hv (aw (P x)))
    have hp : H w (P x) = v := by
      change A w (P (P x)) + Q (P x) = v
      rw [pp,qp,← b,e]
    rw [← hp]
    have k : Ring.inverse (H w) (H w (P x)) = P x :=
      congrArg (fun l : E →L[ℂ] E => l (P x)) (Ring.inverse_mul_cancel _ hw)
    rw [k,qp]
  · intro hzero
    let x := Ring.inverse (H w) v
    have e : A w (P x) + Q x = v :=
      congrArg (fun l : E →L[ℂ] E => l v) (Ring.mul_inverse_cancel _ hw)
    change Q x = 0 at hzero
    rw [← e,hzero,add_zero]
    exact aw _

omit [FiniteDimensional ℂ E] in
theorem holomorphic_nonisolated {P : ℂ → Prop}
    (he : ∃ f : ℂ → E, AnalyticAt ℂ f z ∧ ∀ᶠ w in 𝓝 z, (P w ↔ f w = 0))
    (h : ∃ᶠ w in 𝓝[≠] z, P w) : ∀ᶠ w in 𝓝 z, P w := by
  obtain ⟨f,hf,he⟩ := he
  have hz : ∃ᶠ w in 𝓝[≠] z, f w = 0 :=
    (h.and_eventually (he.filter_mono nhdsWithin_le_nhds)).mono fun _ hw => hw.2.mp hw.1
  have hh := hf.eventually_eq_zero_or_eventually_ne_zero.resolve_right hz
  exact (hh.and he).mono fun _ hw => hw.2.mpr hw.1

end AbsoluteHodge.Bridge.Disk
