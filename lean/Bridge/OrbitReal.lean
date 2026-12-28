module
public import Bridge.DefectIsolation
public import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.MarkedSpreads

/-! A Betti vector on the universal cover descends to a marked component
as soon as its values agree on overlaps. The proof uses actual lifted loops
on the complex base of the component. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.Disk
open OAI.NumberTheory.BirchSwinnertonDyer BSD Plate Sing Topology Filter
open OAI.NumberTheory.Transcendence PeriodBounds.MarkedSystems PeriodBounds.ReturnBounds
open scoped BSD.Common.Analytic

variable {W Z : Hall} {Y : QP W.A} (hY : Y.Proj) {n : ℤ}

private theorem motion_cast {f : Z.Pt → W.A →+* ℂ} (hf : Continuous f)
    {a b : Z.Pt} (e : b = a) (γ : Path a a)
    (w : (Y.B (f a) ℚ).slice n) :
    HEq ((hY.woven.motionQ ℚ ((PathQ.mk (γ.cast rfl e)).push hf)).slice n w)
      ((hY.woven.motionQ ℚ ((PathQ.mk γ).push hf)).slice n w) := by
  subst b
  rfl

private theorem descends (z : Z.Mark) {f : Z.Pt → W.A →+* ℂ} (hf : Continuous f)
    {l : Z.Mark → W.A →+* ℂ} (hl : Continuous l) (e : l = f ∘ Z.loc)
    (s : ∀ x, (Y.B (l x) ℚ).slice n)
    (flat : ∀ y (p : PathQ z y), (hY.woven.motionQ ℚ (p.push hl)).slice n (s z) = s y)
    (overlap : ∀ y, Z.loc y = Z.loc z → HEq (s y) (s z)) :
    ∃ w : (Y.B (f (Z.loc z)) ℚ).slice n, HEq w (s z) ∧
      ∀ γ : PathQ (Z.loc z) (Z.loc z), (hY.woven.motionQ ℚ (γ.push hf)).slice n w = w := by
  subst l
  refine ⟨s z,HEq.rfl,?_⟩
  intro γ
  induction γ using Path.Homotopic.Quotient.ind with | mk γ =>
    let p := Z.covering.liftPath γ.toContinuousMap z γ.source
    have hp : Z.loc ∘ p = γ := Z.covering.liftPath_lifts γ.toContinuousMap z γ.source
    let q : Path z (p 1) := ⟨p,Z.covering.liftPath_zero _ _ _,rfl⟩
    have h : Z.loc (p 1) = Z.loc z := (congrFun hp 1).trans γ.target
    have hh : (PathQ.mk q).push Z.loc.continuous = PathQ.mk (γ.cast rfl h) := by
      apply congrArg PathQ.mk
      ext1
      exact hp
    have he := flat (p 1) (PathQ.mk q)
    rw [PathQ.push_comp _ Z.loc.continuous hf,hh] at he
    exact eq_of_heq ((motion_cast hY hf h γ (s z)).symm.trans
      ((heq_of_eq he).trans (overlap _ h)))

theorem markQ_flat (v : qFiber Y n W.zero) {x y : W.Mark} (p : PathQ x y) :
    (hY.woven.motionQ ℚ (p.push (markEval W).continuous)).slice n (markQ hY v x) =
      markQ hY v y := by
  have e := ((hY.woven.transport ℚ).along_trans
    ((PathQ.some W.zero x).push (markEval W).continuous)
    (p.push (markEval W).continuous) v.val).symm
  rw [← PathQ.push_trans, Subsingleton.elim ((PathQ.some W.zero x).trans p) (PathQ.some W.zero y)] at e
  exact Subtype.ext e

theorem fixedQ_of_overlap {F : Pass Z W} {v : qFiber Y n W.zero}
    (overlap : ∀ x y, Z.loc y = Z.loc x →
      HEq (markQ hY v (F.lift y)) (markQ hY v (F.lift x))) : fixedQ hY v F := by
  refine ⟨Z.zero,descends hY Z.zero (passEval F).continuous
    ((markEval W).continuous.comp F.lift.continuous) (eq_passEval F)
    (fun t => markQ hY v (F.lift t)) ?_ (overlap Z.zero)⟩
  intro y p
  rw [PathQ.push_comp _ F.lift.continuous (markEval W).continuous]
  exact markQ_flat hY v _

end AbsoluteHodge.Bridge.Disk
