module

public import OAI.NumberTheory.Transcendence.PeriodBounds.ThetaGates.LatticeHoles
import OAI.NumberTheory.Transcendence.PeriodBounds.ThetaGates.UnboundedExits
import OAI.NumberTheory.Transcendence.Schanuel.EllipticTwist.ThetaNorm
import OAI.NumberTheory.Transcendence.PeriodBounds.ThetaGates.PuncturedDomainsProofs

public section

theorem OAI.NumberTheory.Transcendence.PeriodBounds.ThetaGates.LatticeExitEstimate.holds :
    OAI.NumberTheory.Transcendence.PeriodBounds.ThetaGates.LatticeExitEstimate :=
  @OAI.NumberTheory.Transcendence.PeriodBounds.ThetaGates.latticeExitEstimate_holds
    (@OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.Plank.holds)
    (@OAI.NumberTheory.Transcendence.Schanuel.EllipticTwist.Potential.of_estimates)
