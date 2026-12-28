module
public import Bridge.GridDevice
public import Bridge.OrbitRealSource
public import OAI.NumberTheory.Transcendence.PeriodBounds.ResidueTerms.ArithmeticShiftProofs
public import OAI.NumberTheory.Transcendence.PeriodBounds.FlagInterpolation.OrientationComparisonProofs

/-! Deduce the positive-measure conclusion directly for chart deposits.
No `Stamped` or change-of-frame hypothesis is required. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.PP
open OAI.NumberTheory.Transcendence PeriodBounds HodgeBounds FourierGates Filter
open Schanuel ShiftedLattice MovingFlags VolumeComparison PriceSelection
open SchwarzBounds LimitStates MarkedSystems K1
attribute [local instance] FieldComparison.CentroidCosts.holds JointSelection.of_prerequisites
  Arena.Facts.holds StateSpace.CoreLaw.holds FullBand.Core.holds ResidueTerms.Claims.holds stock

variable [Digit] {V : Chapel} {Z : Type} [Finite Z] {d : ℕ → Hour V Z}
    {u : Ultrafilter ℕ} {S : Scale ℕ} {k : LogScale S.U} {N : ℕ} {hi α : ℝ}

namespace ChartGrid
abbrev devices (E : ArchCharts V)
    (G : Choices d u → ∀ z, ChartGrid d k N z) (hi : ℝ) :=
  fun m z => (G m z).device E hi

set_option maxHeartbeats 750000 in
theorem from_circuits [OriginalSpaceLaws] [PeriodBounds.FlagTests.Optics] [ArrayRecovery]
    (free : (u : Filter ℕ) ≤ atTop) (tr : S.Trace k)
    (E : ArchCharts V) (plays : ∀ j, (E j).Plays N)
    (G : Choices d u → ∀ z, ChartGrid d k N z)
    (c : Circuits k Therm.front (Device.seen (devices E G hi)) α) :
    Edged k Therm.front α (Device.seen (devices E G hi)) := by
  refine K1.edged (tickets d free) k Therm.front (Device.seen (devices E G hi)) tr.large ?_ ?_
    (of_probes _ _ _ _ (probes_of_jobs _ _ _ free (preparation_of_circuits _ _ _ c)))
  · exact sub_nonneg.mpr Therm.front_lt.le
  · rintro m v ⟨z,rfl⟩ a r
    exact (profile (hi := hi) (G m z) E tr plays).quiet tr.large a r

end ChartGrid
end AbsoluteHodge.Bridge.PP

