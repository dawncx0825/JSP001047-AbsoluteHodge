module
public import Bridge.SeedFly
public import Bridge.SeedUpper
import OAI.NumberTheory.Transcendence.PeriodBounds.PreimageBounds.Windows
import OAI.NumberTheory.Transcendence.PeriodBounds.MahlerSampling.MahlerMeasureProofs
import OAI.NumberTheory.Transcendence.PeriodBounds.ReturnBounds.GenericEtaleProofs
import OAI.NumberTheory.Transcendence.PeriodBounds.MahlerSampling.SamplingResults
import OAI.NumberTheory.Transcendence.PeriodBounds.MapConcentration.SimultaneousLimits

/-! Certified Hilbert windows and arithmetic returns on both kinds of disk. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge
open OAI.NumberTheory.Transcendence.PeriodBounds
open ReturnBounds MahlerSampling MapConcentration

theorem window_complex : WindowComplex :=
  WindowComplex.of_prerequisites MahlerHeightLaws.holds GenericEtale.holds
    EtaleSamplingExists.holds ComplexMapConcentration.of_prerequisites

theorem window_coarse : WindowCoarse :=
  WindowCoarse.of_prerequisites MahlerHeightLaws.holds GenericEtale.holds
    EtaleSamplingExists.holds

theorem arithmetic_returns : Returns :=
  returns_of_windows SeedRetention.upper_height window_coarse

theorem fly : Fly := fly_of_returns arithmetic_returns

end AbsoluteHodge.Bridge

