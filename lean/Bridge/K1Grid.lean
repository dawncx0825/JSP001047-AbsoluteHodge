module
public import Bridge.K1Survey
public import Bridge.K1Transport
public import Bridge.GridEdged
import Bridge.ScreenPPStart
import Bridge.ScreenPPSteam
import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.LevelThreeCurveResults
import OAI.NumberTheory.Transcendence.PeriodBounds.SweepEstimates.SlowClassProofs
import OAI.NumberTheory.Transcendence.PeriodBounds.SweepEstimates.ClampedSpeedsProofs
import OAI.NumberTheory.Transcendence.PeriodBounds.ThetaGates.CoincidenceBoundsProofs

/-! Simultaneous grids for every packet. Each grid uses the gauge,
extension of the embedding and thermal arena selected by the survey. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.K1
open OAI.NumberTheory.Transcendence PeriodBounds HodgeBounds
open Schanuel.MovingFlags VolumeComparison PriceSelection Filter LimitStates
open SweepEstimates CuspComparison PP

attribute [local instance] OriginalSpaceLaws.holds FullBandLaws.holds
  Aura.holds Vec.Flat.holds Vec.Meter.holds SurfaceMetric.Triad.holds

variable [Digit] {V : Chapel} {Z : Type} {d : ℕ → Hour V Z} {U : Ultrafilter ℕ}
    {S : Scale ℕ} {k : LogScale S.U} {N : ℕ}

def Grids (free : (U : Filter ℕ) ≤ atTop) (big : ∀ i, 2 ≤ k.height i)
    (G : Choices d U → ∀ z, ChartGrid d k N z) : Prop :=
  ∀ m z, (G m z).gauge = Vec.gauge ∧
    (G m z).pick = (fun i => (m i).pick z) ∧
    (G m z).arch = ((standard_survey free big m z).hearth big).B.arena

theorem grids
    (chosen : Digit.val = 2 ∨ Digit.val = 5) (trace : S.Trace k)
    (big : ∀ i, 2 ≤ k.height i) (hn : 1 ≤ N) (free : (U : Filter ℕ) ≤ atTop) :
    ∃ G : Choices d U → ∀ z, ChartGrid d k N z, Grids free big G := by
  let := PP.thermal_start
  let := PP.thermal_theta
  obtain ⟨model⟩ := SurfaceMetric.Triad.reef
  have one (m : Choices d U) (z : Z) :=
    grid_from_survey model ThetaGates.CoincidenceEstimates.holds chosen trace big hn m z
      (standard_survey free big m z)
      (survey_rank chosen big (standard_survey free big m z) Vec.Meter.canonical)
  choose G good using one
  exact ⟨G,good⟩

theorem Grids.matches {free : (U : Filter ℕ) ≤ atTop} {big : ∀ i, 2 ≤ k.height i}
    {G : Choices d U → ∀ z, ChartGrid d k N z} (h : Grids free big G) :
    ∀ m z, Vec.Matches (G m z).gauge := by
  intro m z
  rw [(h m z).1]
  exact Vec.Meter.canonical

end AbsoluteHodge.Bridge.K1
