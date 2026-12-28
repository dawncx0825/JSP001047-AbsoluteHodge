module
public import Bridge.GridSupply
import Bridge.K1Inputs
import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.Heat.HeatHomogeneousFieldsProofs
import OAI.NumberTheory.Transcendence.PeriodBounds.SweepEstimates.ClampedSpeedsProofs

/-! A seeded system is testable on a single punctured line. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.Disk.LineSource
open Filter Matrix
open OAI.NumberTheory.Transcendence PeriodBounds PeriodBounds.MarkedSystems
open PeriodBounds.HodgeBounds FourierGates PeriodBounds.SchwarzBounds PP K1
open Schanuel.MovingFlags DigitWindows LimitStates FlagInterpolation SurfaceEnergy Device Topology
open OrbitFrame ArithmeticOrbits

attribute [local instance] binary FullBand.Core.holds
variable {W : Hall} {s : LineSource W}
    {T : s.C.TangentialMarking} {U : HodgeSystem 2 W s.I}
    {n : Type} [Fintype n] [DecidableEq n] {Y : HodgeSystem 2 W n}

def SingleOffers (W : Hall) : Prop :=
  ∀ s : LineSource W, ∀ᶠ N in atTop, Offers (fun _ : Unit => s) N (Ultrafilter.of atTop)

theorem seeded_grid (offer : SingleOffers W) (seed : Y.Seeded)
    (y : Y.Integral) {u : n → ℤ} (ay : AdaptedWeight (Y.fiber W.zero) u) :
    OnGrids (weightScreen Y y u) := by
  let := SurfaceEnergy.DiskErrorBound.holds.{0,1}
  let := StateCosts.holds
  let := Vec.Meter.holds
  let := Vec.Density.holds
  obtain ⟨s,T,U,w,h,aw,hY⟩ := adapted_source seed
  exact ⟨Unit,inferInstance,inferInstance,fun _ => s,
    tested_limit (fun _ : Unit => s) () h aw y ay hY (offer s)⟩

end AbsoluteHodge.Bridge.Disk.LineSource
