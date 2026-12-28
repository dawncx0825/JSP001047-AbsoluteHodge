module
public import Bridge.K1FixedCost
public import Bridge.HodgeEar
public import Bridge.K1Profile
import Bridge.K1Inputs
import OAI.NumberTheory.Transcendence.PeriodBounds.ThetaGates.PuncturedDomainsProofs
import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MetricMesh.ReferenceChartsProofs
import OAI.NumberTheory.Transcendence.PeriodBounds.Crossing.CyclicCrossingProofs
import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.QuotientMetricResults
import OAI.NumberTheory.Transcendence.PeriodBounds.MetricCompletion.SpacePurity

@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.K1
open OAI.NumberTheory.Transcendence PeriodBounds HodgeBounds FourierGates Filter
open Schanuel ShiftedLattice MovingFlags VolumeComparison PriceSelection
open SchwarzBounds LimitStates MarkedSystems PP DiagramBounds SurfaceMetric Arena
open scoped Alphabet
attribute [local instance] FieldComparison.CentroidCosts.holds JointSelection.of_prerequisites
  Arena.Facts.holds StateSpace.CoreLaw.holds FullBand.Core.holds ResidueTerms.Claims.holds stock Plank.holds
  OriginalSpaceLaws.holds flag_optics array_recovery Keel.holds CyclicCoordinates.Claims.holds
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 220000
variable [Digit] {V : Chapel} {Z : Type} {a : ℕ → Hour V Z}
    {U : Ultrafilter ℕ} {S : Scale ℕ} {k : LogScale S.U} {E : ArchCharts V} {α : ℝ}
    {big : ∀ i, 2 ≤ k.height i}

open RankTest
variable {N : ℕ} {free : (U : Filter ℕ) ≤ atTop} {speed : ℕ → ℝ}
    {G : Choices a U → ∀ j, ChartGrid a k N j}

theorem device_price (tr : S.Trace k) (gr : Grids free big G)
    (same : ∀ m z, (G m z).speed = speed) (plays : ∀ j, (E j).Plays N) (hi : ℝ) :
    ∀ᶠ D : ℝ in atTop, ∀ (m : Choices a U) (x : EvaluationWindow a),
      Device.seen (ChartGrid.devices E G hi) m x → Priced k E D x := by
  filter_upwards [eventually_all.mpr fun j =>
    common_cost (plays j) (V.f j).punctured.smallArea speed Therm.front] with D bounds m x seen
  obtain ⟨z,rfl⟩ := seen
  let B : Batch ℕ := ⟨S,(G m z).arch⟩
  have van : B.VanishingBatch := (G m z).van
  have spry (i) : (B.arena i).Spry := (G m z).spry i
  have core := (G m z).grid.toCore
  rw [(gr m z).1,same] at core
  have trace : B.Trace k := tr
  have ok (j : V.J) := budgets (B:=B) trace (chart_bounds _ (gr m z).1)
    (V.f j).punctured.smallArea (plays j)
  intro ε ep h hh J hj
  have cond (j : V.J) := playing_distance (I:=fun _ : Unit => (V.f j).I)
    (fun _ => (ok j).played) (chop_bytes _) J h hh
  filter_upwards [eventually_all.mpr fun j => bounds j trace core ε ep,eventually_all.mpr cond]
    with i pay near j K
  exact ⟨_,pay j K,fun G => near j K (duetRack (V.f j).I K) J hj le_rfl G⟩

#print axioms device_price
end AbsoluteHodge.Bridge.K1
