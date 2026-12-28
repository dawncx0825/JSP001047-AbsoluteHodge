module
public import Bridge.OrbitRealMotion
public import Bridge.OrbitRealMark
public import OAI.NumberTheory.Transcendence.PeriodBounds.GeometricFamilies.BettiCoordinates

/-! Read a geometric Betti marking in cubical cohomology. Its parallelism
follows from the actual probe evaluations in the definition of a marking. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.Disk
open AlgebraicGeometry CategoryTheory TopologicalSpace
open OAI.NumberTheory.BirchSwinnertonDyer BSD Common Plate
open OAI.NumberTheory.Transcendence PeriodBounds.MarkedSystems PeriodBounds.GeometricFamilies
open scoped Common.Analytic

variable {W : Hall} {Y : QP W.A} (hY : Y.Proj) {n : ℤ} {I : Type}
    (m : Marking W I (Cell.single (asSFT Y)) n)

def geometricBasis (s : W.Mark) : Module.Basis I ℚ (qFiber Y n s) :=
  (m.b s).map (fiberRead Y (markEval W s) n)

theorem geometricBasis_apply (s : W.Mark) (j : I) :
    geometricBasis m s j = fiberRead Y (markEval W s) n (m.b s j) :=
  Module.Basis.map_apply ..

def probeParam (q : C(unitInterval,W.Mark)) : Param W.A unitInterval :=
  Param.of ((markEval W).comp q)
    (continuous_ringHom_iff.mp ((markEval W).comp q).continuous)

theorem geometricBasis_motion {s t : W.Mark} (p : PathQ s t) (j : I) :
    (hY.woven.motionQ ℚ (p.push (markEval W).continuous)).slice n (geometricBasis m s j) =
      geometricBasis m t j := by
  induction p using PathSys.path_induction with
  | step a ha =>
    let q : C(unitInterval,W.Mark) := ⟨a,ha⟩
    let σ := probeParam q
    obtain ⟨w,hw⟩ := m.flat q j
    have e (u : unitInterval) :
        geometricBasis m (a u) j = fiberRead Y (σ u) n
          ((Cell.single (asSFT Y)).evB ℚ n (schemeParam σ) u rfl w) :=
      (geometricBasis_apply m (a u) j).trans (congrArg (fiberRead Y (σ u) n) (hw u).symm)
    rw [e,e,← PathQ.push_comp]
    change (hY.woven.motionQ ℚ (PathSys.unitPath.push σ.continuous_val)).slice n _ = _
    rw [hY.woven.motionQ_push]
    exact motion_evaluation Y σ n hY w PathSys.unitPath

theorem markQ_basis (s : W.Mark) (j : I) :
    markQ hY (geometricBasis m W.zero j) s = geometricBasis m s j :=
  geometricBasis_motion hY m _ j

theorem fiberRead_remark {a b : W.Pt} (e : a = b)
    (x : (Cell.single (asSFT Y)).HB (W.seat a) ℚ n) :
    relocate (congrArg (evalHall W) e) (fiberRead Y (evalHall W a) n x) =
      fiberRead Y (evalHall W b) n (Marking.remark e x) := by
  subst b
  rfl

variable [Fintype I] [DecidableEq I] {X : ArithmeticSystem 2 W I}

theorem geometric_columns (h : m.DefinesArithmeticTransport X) :
    BettiColumns hY X (geometricBasis m W.zero) := by
  intro s t e j
  simp only [markQ_basis]
  rw [geometricBasis_apply]
  refine (fiberRead_remark (Y := Y) (n := n) e (m.b s j)).trans ?_
  rw [h.shift]
  erw [map_sum (fiberRead Y (markEval W t) n)]
  apply Finset.sum_congr rfl
  intro i _
  exact map_smul (fiberRead Y (markEval W t) n) ((X.shift s t e).val i j) (m.b t i)

end AbsoluteHodge.Bridge.Disk
