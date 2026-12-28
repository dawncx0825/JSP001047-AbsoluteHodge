module
public import OAI.NumberTheory.Transcendence.PeriodBounds.FlagTests.SelectionExistence
public import OAI.NumberTheory.Transcendence.PeriodBounds.FlagTests.FiniteComparisonProofs
public import OAI.NumberTheory.Transcendence.PeriodBounds.FlagTests.PointwiseBoundProofs
public import OAI.NumberTheory.Transcendence.PeriodBounds.FlagTests.Balance
public import OAI.NumberTheory.Transcendence.PeriodBounds.FlagTests.ColdRealization
public import OAI.NumberTheory.Transcendence.PeriodBounds.FlagTests.ColdWireProof
public import OAI.NumberTheory.Transcendence.PeriodBounds.FlagTests.BinaryTag
public import OAI.NumberTheory.Transcendence.PeriodBounds.FlagTests.SwitchCalculations
public import OAI.NumberTheory.Transcendence.PeriodBounds.FlagTests.TemplatePresentations
public import OAI.NumberTheory.Transcendence.PeriodBounds.SectorLimits.EdgeProofs
public import OAI.NumberTheory.Transcendence.PeriodBounds.TensorArrays.LiteralCalculus
public import OAI.NumberTheory.Transcendence.PeriodBounds.TensorArrays.ChargeBounds
public import OAI.NumberTheory.Transcendence.Schanuel.ExteriorCost.Occupation

/-! Assemble the price-selection input using only the tablet, panel and
one-variable switch estimates needed in the cold-wire argument. -/
public section
namespace AbsoluteHodge.Bridge.K1
open OAI.NumberTheory.Transcendence PeriodBounds FlagTests

theorem optics [OperatorBounds] : FlagTests.Optics := by
  have h1 : SectorLimits.FiniteEdge := SectorLimits.FiniteEdge.holds
  have h2 : Slate := Slate.holds
  have h3 : PresentationLaws := PresentationLaws.of_prerequisites
    TensorArrays.TabletCalculus.of_prerequisites TensorArrays.Quotation.of_prerequisites
  have h4 : ColdSwitchLaws :=
    ColdSwitchLaws.of_prerequisites Schanuel.ExteriorCost.SwitchLimit.of_estimates
  exact Optics.of_prerequisites LocalPriceBounds.holds
    (FlagSwitchEstimates.of_prerequisites ColdWireLaws.of_prerequisites)

end AbsoluteHodge.Bridge.K1
