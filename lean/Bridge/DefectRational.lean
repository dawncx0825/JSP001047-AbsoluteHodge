module
public import Bridge.DefectCouple
public import Bridge.CurveInvariantLattice

/-! Use the prescribed rational Betti vector for geometric monodromy.
Its scalar extension at the chosen marking detects the Hodge locus. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.Disk
open OAI.NumberTheory.BirchSwinnertonDyer BSD Common Plate Sing Topology Filter
open OAI.NumberTheory.Transcendence PeriodBounds.MarkedSystems PeriodBounds.ReturnBounds
open scoped BSD.Common.Analytic

variable {W Z : Hall} {Y : QP W.A} (hY : Y.Proj) {n : ℤ}

abbrev qFiber (Y : QP W.A) (n : ℤ) (x : W.Mark) :=
  (Y.B (markEval W x) ℚ).slice n

abbrev toComplex {r : W.A →+* ℂ} (v : (Y.B r ℚ).slice n) : (Y.B r ℂ).slice n :=
  (bCoeff _ (algebraMap ℚ ℂ).toAddMonoidHom).slice n v

def markQ (v : qFiber Y n W.zero) (x : W.Mark) : qFiber Y n x :=
  (hY.woven.motionQ ℚ ((PathQ.some W.zero x).push (markEval W).continuous)).slice n v

theorem markQ_complex (v : qFiber Y n W.zero) (x : W.Mark) :
    toComplex (markQ hY v x) = carry hY W.zero x (toComplex v) :=
  Subtype.ext (hY.woven.universal.motionQ_bCoeff _ _ v.val).symm

def fixedQ (v : qFiber Y n W.zero) (F : Pass Z W) : Prop :=
  ∃ (z : Z.Mark) (w : (Y.B (passEval F (Z.loc z)) ℚ).slice n),
    HEq w (markQ hY v (F.lift z)) ∧ ∀ γ : PathQ (Z.loc z) (Z.loc z),
      (hY.woven.motionQ ℚ (γ.push (passEval F).continuous)).slice n w = w

private theorem toComplex_eq {r s : W.A →+* ℂ} (e : r = s)
    {v : (Y.B r ℚ).slice n} {w : (Y.B s ℚ).slice n} (h : HEq v w) :
    HEq (toComplex v) (toComplex w) := by
  subst s
  exact heq_of_eq (congrArg _ (eq_of_heq h))

theorem fixedQ.complex {v : qFiber Y n W.zero} {F : Pass Z W} (h : fixedQ hY v F) :
    fixedOnPass hY (toComplex v) F := by
  obtain ⟨z,w,hw,h⟩ := h
  refine ⟨z,toComplex w,?_,fun γ => Subtype.ext ?_⟩
  · rw [← markQ_complex]
    exact toComplex_eq (congrFun (eq_passEval F).symm z) hw
  · exact (hY.woven.universal.motionQ_bCoeff (γ.push (passEval F).continuous)
      (algebraMap ℚ ℂ).toAddMonoidHom w.val).trans
      (congrArg (complexBetti (S := Y.pt _)) (congrArg Subtype.val (h γ)))

theorem measured_zero_Q (v : qFiber Y n W.zero) (p : ℤ) (x : W.Mark) :
    measured hY (toComplex v) p x = 0 ↔
      complexBetti (markQ hY v x).val ∈ (Y.MH (markEval W x)).F p := by
  rw [measured_zero,← markQ_complex]
  rfl

theorem measured_zero_origin (v : qFiber Y n W.zero) (p : ℤ) :
    measured hY (toComplex v) p W.zero = 0 ↔
      complexBetti v.val ∈ (Y.MH (markEval W W.zero)).F p := by
  rw [measured_zero,carry_refl]
  rfl

variable {σ ι : Type} [Fintype σ] [Fintype ι] {g : ι → W.A} {idx : σ → ι}

theorem flatAlong_of_fixedQ (c : ℕ → Couple W g idx) (v : qFiber Y n W.zero)
    (hv : ∀ᶠ i in atTop, fixedQ hY v (c i).pass)
    (p : ℤ) (d : fiber Y n W.zero → ℝ) :
    FlatAlong c (d ∘ measured hY (toComplex v) p) :=
  flatAlong_of_fixed hY c _ (hv.mono fun _ h => fixedQ.complex hY h) p d

end AbsoluteHodge.Bridge.Disk
