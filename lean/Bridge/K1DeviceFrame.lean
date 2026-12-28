module
public import Bridge.K1DevicePrice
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

theorem framed_devices [Finite Z] [Nonempty Z] [T2Space V.T]
    (chosen : Digit.val = 2 ∨ Digit.val = 5) (tr : S.Trace k)
    (env : KEnv k a E N α) (gr : Grids free env.big G)
    (same : ∀ m z, (G m z).speed = speed) (hi : ℝ) :
    Framed k Therm.front α (Device.seen (ChartGrid.devices E G hi)) := by
  obtain ⟨T,_,norm,pos,active,service⟩ := positive_venue env.spread env.pulse
  obtain ⟨D,hD,price⟩ :=
    ((eventually_ge_atTop 0).and (device_price tr gr same env.plays hi)).exists
  have tests := FixedCost.betti_priced (S:=S) (k:=k) (big:=env.big) (a:=a) (U:=U)
    (α:=α) env.plays norm pos hD
  have turns := FixedCost.ears_of_peaks (mesh_of_grid Grid.grid_principle)
    (FixedCost.peaks_of_paths (FixedCost.paths_of_seats tests))
  apply framed_of_edged
  apply edged_of_pairs
  intro x y hx hy d _ s valid
  have ax := fun m => ear_of_seen tr gr env.size env.plays (hx m)
  have ay := fun m => ear_of_seen tr gr env.size env.plays (hy m)
  have done := FixedCost.measured_ears chosen ax ay (fun m => price m _ (hx m))
    (fun m => price m _ (hy m)) active service turns
  refine edged_of_measured (big := env.big) (E := E) free chosen ?_ done s valid
  rintro m v (rfl|rfl)
  · exact ax m
  · exact ay m

#print axioms framed_devices
end AbsoluteHodge.Bridge.K1
