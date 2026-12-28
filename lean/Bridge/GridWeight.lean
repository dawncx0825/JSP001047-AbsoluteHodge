module
public import Bridge.GridSeed
public import Bridge.BasisTwist
public import Bridge.RationalMeasurement
import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.Polarizations.Glow

/-! Use the seeded effective row on the same pointed base as the one-step flag. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge
open AlgebraicGeometry Matrix Filter
open OAI.NumberTheory.BirchSwinnertonDyer BSD Common Plate Sing
open OAI.NumberTheory.Transcendence PeriodBounds PeriodBounds.MarkedSystems PeriodBounds.GeometricFamilies
open OrbitFrame Isolate Disk PeriodBounds.ArithmeticOrbits PeriodBounds.ReturnBounds
open scoped BSD.Common.Analytic
attribute [local instance] binary arena_laws


open PeriodBounds.SchwarzBounds

theorem geometric_weight {V : Hall} {Y : QP V.A} (hY : Y.Proj)
    {p : ℕ} {I : Type} [DecidableEq I] [Fintype I]
    (m : Marking V I (Cell.single (asSFT Y)) (2*(p:ℤ)))
    {X : Panel 2 V I} (hm : m.DefinesRail X.toHodgeSystem)
    {D : Hall} (g : Pass D V) :
    AdaptedWeight ((raised (rowPanel (X.pull g) p) p).fiber D.zero) (fun _ => 2*(p:ℤ)) := by
  obtain ⟨B,hB⟩ := projective_glow.polar_single (Y := asSFT Y) Y.smooth (asSFT_projective Y hY) m hm
  exact single_raised (X := X.pull g) (s := D.zero) (hB.weight (g.lift D.zero))

end AbsoluteHodge.Bridge
