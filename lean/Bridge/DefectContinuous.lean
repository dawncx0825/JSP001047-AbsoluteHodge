module
public import Bridge.HodgePropagate

/-! Continuity of the canonical projection for two complementary subspaces.
Separate continuous lifts of individual vectors in the two spaces suffice. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.Disk
open Filter Topology Module

variable {A E : Type} [TopologicalSpace A] [NormedAddCommGroup E] [NormedSpace ℂ E]
    [FiniteDimensional ℂ E] {F G : A → Submodule ℂ E} {z : A}

def liftsAt (F : A → Submodule ℂ E) (z : A) : Prop :=
  ∀ v ∈ F z, ∃ f : A → E, f z = v ∧ ContinuousAt f z ∧ ∀ᶠ t in 𝓝 z, f t ∈ F t

theorem liftsAt.operator (h : liftsAt F z) (P : E →ₗ[ℂ] E) (hp : ∀ v, P v ∈ F z) :
    ∃ T : A → E →L[ℂ] E, T z = P.toContinuousLinearMap ∧ ContinuousAt T z ∧
      ∀ᶠ w in 𝓝 z, ∀ v, T w v ∈ F w := by
  let b := finBasis ℂ E
  choose f e hf hF using fun i => h _ (hp (b i))
  let L : (Fin (finrank ℂ E) → E) →ₗ[ℂ] E →L[ℂ] E :=
    LinearMap.toContinuousLinearMap.toLinearMap.comp (b.constr ℂ).toLinearMap
  refine ⟨fun w => L (fun i => f i w), ?_, ?_, ?_⟩
  · apply congrArg LinearMap.toContinuousLinearMap
    exact b.ext fun i => (b.constr_basis ℂ _ i).trans (e i)
  · exact L.continuous_of_finiteDimensional.continuousAt.comp (continuousAt_pi.mpr hf)
  · filter_upwards [eventually_all.mpr hF] with w hw v
    change (b.constr ℂ (fun i => f i w)) v ∈ F w
    rw [Basis.constr_apply_fintype]
    exact (F w).sum_mem fun i _ => (F w).smul_mem _ (hw i)

theorem continuous_projection (h : ∀ w, IsCompl (F w) (G w))
    (hf : liftsAt F z) (hg : liftsAt G z) (v : E) :
    ContinuousAt (fun w => (G w).projection (F w) (h w).symm v) z := by
  let := FiniteDimensional.complete ℂ E
  obtain ⟨T,ea,ha,ma⟩ := hf.operator _ (Submodule.projection_apply_mem (h z))
  obtain ⟨B,eb,hb,mb⟩ := hg.operator _ (Submodule.projection_apply_mem (h z).symm)
  let D := fun w => T w + B w
  have one : D z = 1 := by
    unfold D
    rw [ea, eb, ← map_add, Submodule.projection_add_projection_eq_id]
    rfl
  have hd : ContinuousAt D z := ha.add hb
  have hi : ContinuousAt (fun w => Ring.inverse (D w)) z := by
    apply ContinuousAt.comp (f := D) (g := Ring.inverse) _ hd
    rw [one]
    exact (analyticAt_inverse (𝕜 := ℂ) (1 : (E →L[ℂ] E)ˣ)).continuousAt
  have hc : ContinuousAt (fun w => (B w * Ring.inverse (D w)) v) z :=
    (ContinuousLinearMap.apply ℂ E v).continuous.continuousAt.comp (hb.mul hi)
  apply hc.congr
  have units : ∀ᶠ w in 𝓝 z, IsUnit (D w) :=
    hd.eventually (Units.isOpen.eventually_mem (show IsUnit (D z) by rw [one]; exact isUnit_one))
  filter_upwards [units,ma,mb] with w hw aw bw
  let x := Ring.inverse (D w) v
  have e : T w x + B w x = v := congrArg (fun l : E →L[ℂ] E => l v) (Ring.mul_inverse_cancel _ hw)
  change B w x = _
  rw [← e,map_add,Submodule.projection_apply_eq_zero_iff (h w).symm |>.mpr (aw x),zero_add]
  exact (Submodule.projection_apply_left (h w).symm ⟨_,bw x⟩).symm

end AbsoluteHodge.Bridge.Disk
