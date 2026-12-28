module
public import Bridge.DefectRational
public import Bridge.DefectContinuous

/-! Lift only the Hodge filtration in one fixed frame. Complex conjugation
is constant in that frame and supplies the opposite filtration. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.Disk
open OAI.NumberTheory.BirchSwinnertonDyer BSD Common Plate Sing Topology Filter
open OAI.NumberTheory.Transcendence PeriodBounds.MarkedSystems PeriodBounds.ReturnBounds
open scoped BSD.Common.Analytic

variable {W : Hall} {Y : QP W.A} (hY : Y.Proj) {n : ℤ}
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    (e : fiber Y n W.zero ≃ₗ[ℂ] E)

def markedFrame (x : W.Mark) : fiber Y n x ≃ₗ[ℂ] E :=
  let γ := (PathQ.some x W.zero).push (markEval W).continuous
  (LinearEquiv.ofBijective
    (show fiber Y n x →ₗ[ℂ] fiber Y n W.zero from
      { toFun := (hY.woven.motionQ ℂ γ).slice n
        map_add' := map_add _
        map_smul' := fun t v => Subtype.ext ((hY.woven.universal.motionQ_linear ℂ ℂ γ).map_smul t v.val) })
    (((hY.woven.motionQ ℂ γ).bijective_iff_slice.mp
      (hY.woven.universal.motionQ_bijective ℂ γ)) n)).trans e

def markedF (p : ℤ) (x : W.Mark) : Submodule ℂ E :=
  (cutF Y (markEval W x) n p).map (markedFrame hY e x).toLinearMap

def markedG (p : ℤ) (x : W.Mark) : Submodule ℂ E :=
  (cutG Y (markEval W x) n p).map (markedFrame hY e x).toLinearMap

omit [FiniteDimensional ℂ E] in
theorem markedCompl (p : ℤ) (x : W.Mark) :
    IsCompl (markedF hY e p x) (markedG hY e (n+1-p) x) :=
  Submodule.isCompl_map (markedFrame hY e x) (opposed Y _ n p hY)

def markedBar : E →ₗ[ℝ] E where
  toFun x := e (conjugate Y (markEval W W.zero) n (e.symm x))
  map_add' x y := by rw [map_add,map_add,map_add]
  map_smul' a x := by
    change e (conjugate _ _ _ (e.symm (a • x))) = a • e (conjugate _ _ _ (e.symm x))
    rw [← Complex.coe_smul,← Complex.coe_smul a (e _),map_smul e.symm,← map_smul e]
    apply congrArg e
    apply Subtype.ext
    have H := bCoeff_semilinear (Y.pt (markEval W W.zero)) (starRingEnd ℂ).toAddMonoidHom
      (starRingEnd ℂ) (fun r y => map_mul (starRingEnd ℂ) _ _) (a : ℂ) (e.symm x).val
    rw [Complex.conj_ofReal] at H
    exact H

omit [FiniteDimensional ℂ E] in
theorem markedBar_frame (x : W.Mark) (v) :
    markedBar e (markedFrame hY e x v) =
      markedFrame hY e x (conjugate Y (markEval W x) n v) := by
  change e (conjugate _ _ _ (e.symm (e _))) = e _
  rw [LinearEquiv.symm_apply_apply]
  exact congrArg e (Subtype.ext (hY.woven.universal.motionQ_bCoeff
    ((PathQ.some x W.zero).push (markEval W).continuous)
    (starRingEnd ℂ).toAddMonoidHom v.val).symm)

theorem liftsAt.markedG {p : ℤ} {x : W.Mark} (h : liftsAt (markedF hY e p) x) :
    liftsAt (markedG hY e p) x := by
  rintro _ ⟨v,hv,rfl⟩
  obtain ⟨f,hf,cf,ef⟩ := h _ ⟨_,conjugate_G Y _ _ _ hv,rfl⟩
  refine ⟨fun y => markedBar e (f y), ?_,
    (markedBar e).continuous_of_finiteDimensional.continuousAt.comp cf,?_⟩
  · exact (congrArg (markedBar e) hf).trans ((markedBar_frame hY e x _).trans
      (congrArg (markedFrame hY e x) (conjugate_twice Y _ _ _)))
  · filter_upwards [ef] with y hy
    obtain ⟨w,hw,he⟩ := hy
    rw [← he]
    exact ⟨_,conjugate_F Y _ _ _ hw,(markedBar_frame hY e y w).symm⟩

omit [FiniteDimensional ℂ E] in
theorem measured_projection (p : ℤ) (v : fiber Y n W.zero) (x : W.Mark) :
    e (measured hY v p x) =
    (markedG hY e (n+1-p) x).projection (markedF hY e p x) (markedCompl hY e p x).symm (e v) := by
  have he := projection_natural (opposed Y (markEval W x) n p hY).symm
    (markedCompl hY e p x).symm (markedFrame hY e x).toLinearMap.toAddMonoidHom
    (fun w hw => ⟨w,hw,rfl⟩) (fun w hw => ⟨w,hw,rfl⟩) (carry hY W.zero x v)
  refine he.trans (congrArg _ ?_)
  change e (carry hY x W.zero (carry hY W.zero x v)) = e v
  rw [carry_trans,carry_refl]

theorem measured_continuousAt (p : ℤ) (v : fiber Y n W.zero) (x : W.Mark)
    (hf : liftsAt (markedF hY e p) x) (hg : liftsAt (markedF hY e (n+1-p)) x) :
    ContinuousAt (fun y => e (measured hY v p y)) x :=
  (continuous_projection (markedCompl hY e p) hf (liftsAt.markedG hY e hg) (e v)).congr
    (Eventually.of_forall fun y => (measured_projection hY e p v y).symm)

end AbsoluteHodge.Bridge.Disk
