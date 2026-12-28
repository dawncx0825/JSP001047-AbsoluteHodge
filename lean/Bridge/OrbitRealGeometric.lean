module
public import Bridge.OrbitRealAnchor
public import Bridge.OrbitRealDegree

/-! Transfer local arithmetic fixedness to the specified rational class
of a smooth projective family with its geometric marking. -/
@[expose] public noncomputable section
set_option maxHeartbeats 650000
namespace AbsoluteHodge.Bridge.Disk
open OAI.NumberTheory.BirchSwinnertonDyer BSD Common Plate Sing Filter
open OAI.NumberTheory.Transcendence MumfordTate.Spec
open PeriodBounds PeriodBounds.MarkedSystems PeriodBounds.ReturnBounds PeriodBounds.GeometricFamilies
open PeriodBounds.ArithmeticOrbits PeriodBounds.SchwarzBounds Matrix OrbitFrame Isolate
open scoped BSD.Common.Analytic
attribute [local instance] binary
variable {W : Hall} {Y : QP W.A} (hY : Y.Proj) {d : ℕ} (hd : Y.Dim d)
    {p : ℕ} {I ι : Type} [Fintype I] [DecidableEq I] [Fintype ι] {g : ι → W.A}
    (v : qFiber Y (2*(p:ℤ)) W.zero) 
    (m : Marking W I (Cell.single (asSFT Y)) (2*(p:ℤ)))
    {X : Panel 2 W I} {Z : Screen W (Option I)}
variable [HorizontalClosure] [Arena.Facts]
include hd in
theorem trailFixedQ_of_geometric
    (hm : m.DefinesRail X.toHodgeSystem)
    (hv : complexBetti v.val ∈ (Y.MH (markEval W W.zero)).F p)
    (hx : X.Sound) (int : X.toArithmeticSystem.Integral)
    (labels : ResidueLabelExistence) (ho : FullOrbitBound) (hz : FullComparisonData Z)
    (ht : UnitTwist Z.ρ (rowPanel_integral int p).onAnchorZ)
    (hc : ∀ (w : I → ℤ) (a : ℚ), Clears (fun j => (geometricBasis m W.zero).repr v j) w a →
      ∃ᶠ N in atTop, PositiveAt (markedScreen (rowPanel_integral int p) (mark w)) N) :
    trailFixedQ hY v g := by
  obtain ⟨B,hB⟩ := geometric_pure hY m hm hd
  exact trailFixedQ_of_degree (X:=X) hY (geometric_columns hY m hm.toDefinesArithmeticTransport)
    ((geometricBasis m W.zero).sum_repr v) (geometric_hodge hY m hm v hv) hx int hB
    labels ho hz ht hc

end AbsoluteHodge.Bridge.Disk
