module
public import Bridge.K1TagPrice
public import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.FourierGates.ArrayRecoveryProof
public import OAI.NumberTheory.Transcendence.VolumeComparison.ExpressionTestsProofs
public import OAI.NumberTheory.Transcendence.VolumeComparison.MeanEstimateProofs
public import OAI.NumberTheory.Transcendence.VolumeComparison.GateCompiler.PacketBounds
public import OAI.NumberTheory.Transcendence.VolumeComparison.GateCompiler.Continuity
public import OAI.NumberTheory.Transcendence.VolumeComparison.GateCompiler.Factorization
public import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.FourierGates.RecoveryProof
public import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.FourierGates.EchoProof
public import OAI.NumberTheory.Transcendence.PeriodBounds.Amplification.DiskApproximation
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.JetCost.UniformDiskBounds

/-! Recover the geometric comparison from the arithmetic array: primitive
price tests, a common approximation for the two operands, and two circles. -/
public section
namespace AbsoluteHodge.Bridge.K1
open OAI.NumberTheory.Transcendence PeriodBounds HodgeBounds FourierGates VolumeComparison
open SurfaceEnergy JetCost

theorem array [InterpolationSystem] (breeze : JetCost.Breeze)
    (panel : PanelQuote) : ArrayRecovery := by
  have h1 : ExpressionTests := ExpressionTests.holds
  have h2 : MeanEstimate := MeanEstimate.holds
  have h3 : CommonInput := CommonInput.of_prerequisites
  have h4 : PairApproximation := PairApproximation.of_prerequisites EvaluationScale.Paid.of_prerequisites
  have h5 : LiftConstruction := LiftConstruction.of_prerequisites
  have h6 : AmplifiedTests := AmplifiedTests.of_prerequisites (tag_prices panel)
  have h7 : JetCost.Breeze := breeze
  have h8 : Whole.Sidecar := Whole.Sidecar.of_prerequisites
  have h9 : FourierGates.Echo := FourierGates.Echo.of_prerequisites Recovery.of_prerequisites
  exact ArrayRecovery.of_prerequisites

end AbsoluteHodge.Bridge.K1
