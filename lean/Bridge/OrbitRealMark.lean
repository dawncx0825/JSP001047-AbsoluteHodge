module
public import Bridge.OrbitReal
public import Bridge.OrbitRealRows

/-! Interpret the integral row in an actual rational Betti frame.
An equivariant family of columns suffices, for instance the projections
of a full marking to a single homogeneous degree. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.Disk
open OAI.NumberTheory.BirchSwinnertonDyer BSD Plate Sing Filter
open OAI.NumberTheory.Transcendence PeriodBounds.MarkedSystems PeriodBounds.ReturnBounds
open PeriodBounds.ArithmeticOrbits Matrix OrbitFrame Isolate
open scoped BSD.Common.Analytic

variable {W Z : Hall} {Y : QP W.A} (hY : Y.Proj) {n : ℤ}
    {I : Type} [Fintype I] [DecidableEq I] {X : ArithmeticSystem 2 W I}
    {M : ArithmeticSystem 2 W (Option I)} {b : I → qFiber Y n W.zero}

def relocate {r s : W.A →+* ℂ} (e : r = s) :
    (Y.B r ℚ).slice n →ₗ[ℚ] (Y.B s ℚ).slice n := e ▸ LinearMap.id

theorem relocate_heq {r s : W.A →+* ℂ} (e : r = s) (x : (Y.B r ℚ).slice n) :
    HEq (relocate e x) x := by
  subst s
  rfl

def remarkQ {s t : W.Mark} (e : W.loc s = W.loc t) :
    qFiber Y n s →ₗ[ℚ] qFiber Y n t :=
  relocate (congrArg (evalHall W) e)

theorem remarkQ_heq {s t : W.Mark} (e : W.loc s = W.loc t) (x : qFiber Y n s) :
    HEq (remarkQ e x) x := relocate_heq _ _

/-- The usual column change-of-marking identity, on the specified Betti slice. -/
def BettiColumns (X : ArithmeticSystem 2 W I) (b : I → qFiber Y n W.zero) : Prop :=
  ∀ s t (e : W.loc s = W.loc t) j,
    remarkQ e (markQ hY (b j) s) =
      ∑ i, (X.shift s t e).val i j • markQ hY (b i) t

/-- Matrix condition on the dual, including the added trivial summand. -/
def DualBlock (X : ArithmeticSystem 2 W I) (M : ArithmeticSystem 2 W (Option I)) : Prop :=
  ∀ s t (e : W.loc s = W.loc t),
    (∀ j, (M.shift s t e).val none (some j) = 0) ∧
    ∀ i j, (M.shift s t e).val (some i) (some j) = (X.shift s t e)⁻¹.val j i

omit [DecidableEq I] in
theorem markQ_sum (u : I → ℚ) (s : W.Mark) :
    markQ hY (∑ j, u j • b j) s = ∑ j, u j • markQ hY (b j) s := by
  let f := ((hY.woven.motionQ ℚ ((PathQ.some W.zero s).push (markEval W).continuous)).slice n).toRatLinearMap
  change f _ = ∑ j, u j • f (b j)
  rw [map_sum]
  simp only [map_smul]

theorem BettiColumns.move (hb : BettiColumns hY X b) (u : I → ℚ)
    (s t : W.Mark) (e : W.loc s = W.loc t) :
    remarkQ e (markQ hY (∑ j, u j • b j) s) =
      markQ hY (∑ i, ((X.shift s t e).val *ᵥ u) i • b i) t := by
  rw [markQ_sum,markQ_sum,map_sum]
  simp only [map_smul,hb s t e,Finset.smul_sum,smul_smul,mulVec,dotProduct,Finset.sum_smul]
  rw [Finset.sum_comm]
  simp only [mul_comm (u _)]

theorem fixedQ_of_gamma (hb : BettiColumns hY X b) (hm : DualBlock X M)
    {F : Pass Z W} {v : qFiber Y n W.zero} {u : I → ℚ} {w : I → ℤ} {d : ℚ}
    (hv : ∑ j, u j • b j = v) (hd : Clears u w d)
    (hf : ∀ a ∈ Gamma M F, coords ℚ_[2] w ᵥ* a.val = coords ℚ_[2] w) :
    fixedQ hY v F := by
  subst v
  apply fixedQ_of_overlap
  intro x y e
  obtain ⟨hz,hs⟩ := hm _ _ (F.overlaps e)
  have h := clear_fixed hd _ _ hz hs (shift_fixed hf y x e)
  have he := BettiColumns.move hY hb u _ _ (F.overlaps e)
  rw [h] at he
  exact (remarkQ_heq _ _).symm.trans (heq_of_eq he)

end AbsoluteHodge.Bridge.Disk
