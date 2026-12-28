module
public import PeriodBridge.CutProof
public import OAI.NumberTheory.Transcendence.Curves.Connectivity
public import OAI.NumberTheory.Transcendence.Curves.Cover.Descent
public import OAI.NumberTheory.Transcendence.Curves.Localization.Trace
public import OAI.NumberTheory.Transcendence.Curves.Paths.Affine
public import OAI.NumberTheory.Transcendence.Curves.Paths.Cuts
public import OAI.NumberTheory.Transcendence.Curves.Paths.KillOne
public import OAI.NumberTheory.Transcendence.Curves.Shrink
public import OAI.NumberTheory.Transcendence.Deep.Artin.BettiProof
public import OAI.NumberTheory.Transcendence.Deep.Artin.Curve
public import OAI.NumberTheory.Transcendence.Deep.Artin.Full
public import OAI.NumberTheory.Transcendence.Deep.Artin.IntegralProof
public import OAI.NumberTheory.Transcendence.Deep.Artin.Proper
public import OAI.NumberTheory.Transcendence.Deep.Et.Coherence
public import OAI.NumberTheory.Transcendence.Deep.Et.IntegralBC
public import OAI.NumberTheory.Transcendence.Deep.Et.LocalBC
public import OAI.NumberTheory.Transcendence.Deep.PBC.Devissage
public import OAI.NumberTheory.Transcendence.Deep.PBC.PointNorm
public import OAI.NumberTheory.Transcendence.Deep.PBC.ProperBC
public import OAI.NumberTheory.Transcendence.Deep.PBC.SpecialVanishing
public import OAI.NumberTheory.Transcendence.Deep.ProjectiveLine.Arch
public import OAI.NumberTheory.Transcendence.Deep.ProjectiveLine.ChartFacts
public import OAI.NumberTheory.Transcendence.Deep.ProjectiveLine.Formula
public import OAI.NumberTheory.Transcendence.Deep.ProjectiveLine.HeightFacts
public import OAI.NumberTheory.Transcendence.Deep.ProjectiveLine.Hyperplane
public import OAI.NumberTheory.Transcendence.Deep.ProjectiveLine.InductionProof
public import OAI.NumberTheory.Transcendence.Deep.ProjectiveLine.Symbol
public import OAI.NumberTheory.Transcendence.Eff.DNF
public import OAI.NumberTheory.Transcendence.Eff.QE
public import OAI.NumberTheory.Transcendence.Geo.An.Connectivity
public import OAI.NumberTheory.Transcendence.Geo.An.EtaleStep
public import OAI.NumberTheory.Transcendence.Geo.Betti.AnRegularProof
public import OAI.NumberTheory.Transcendence.Geo.Limit.Approximation
public import OAI.NumberTheory.Transcendence.Geo.QC.DirectImage
public import OAI.NumberTheory.Transcendence.Geo.Resolution.Main
public import OAI.NumberTheory.Transcendence.Geo.SA.TopologyStep
public import OAI.NumberTheory.Transcendence.Geo.Topos.ContinuityProof
public import OAI.NumberTheory.Transcendence.Lefschetz.HBFiniteProof

public section

theorem OAI.NumberTheory.Transcendence.SchFTInduction.ChartFacts.assembled :
    OAI.NumberTheory.Transcendence.SchFTInduction.ChartFacts :=
  @OAI.NumberTheory.Transcendence.SchFTInduction.ChartFacts.assemblyStep

theorem OAI.NumberTheory.Transcendence.ResolutionInduction.HeightFacts.assembled :
    OAI.NumberTheory.Transcendence.ResolutionInduction.HeightFacts :=
  @OAI.NumberTheory.Transcendence.ResolutionInduction.HeightFacts.assemblyStep

theorem OAI.NumberTheory.Transcendence.ResolutionInduction.assembled :
    OAI.NumberTheory.Transcendence.ResolutionInduction :=
  @OAI.NumberTheory.Transcendence.ResolutionInduction.assemblyStep
    (@OAI.NumberTheory.Transcendence.ResolutionInduction.HeightFacts.assembled)
    (@OAI.NumberTheory.Transcendence.Resolution.assembled)

theorem OAI.NumberTheory.Transcendence.SchFTInduction.assembled :
    OAI.NumberTheory.Transcendence.SchFTInduction :=
  @OAI.NumberTheory.Transcendence.SchFTInduction.assemblyStep
    (@OAI.NumberTheory.Transcendence.SchFTInduction.ChartFacts.assembled)
    (@OAI.NumberTheory.Transcendence.Resolution.assembled)
    (@OAI.NumberTheory.Transcendence.ResolutionInduction.assembled)

theorem OAI.NumberTheory.Transcendence.Spread.BasicFacts.assembled.{«u»} :
    OAI.NumberTheory.Transcendence.Spread.BasicFacts.{«u»} :=
  @OAI.NumberTheory.Transcendence.Spread.BasicFacts.assemblyStep.{«u»}

theorem OAI.NumberTheory.Transcendence.EtCoherence.assembled :
    OAI.NumberTheory.Transcendence.EtCoherence :=
  @OAI.NumberTheory.Transcendence.EtCoherence.assemblyStep
    (@OAI.NumberTheory.Transcendence.Spread.BasicFacts.assembled.{0})

theorem OAI.NumberTheory.Transcendence.SiteTower.Continuity.assembled.{«u», «v», «w», «a», «b»} :
    OAI.NumberTheory.Transcendence.SiteTower.Continuity.{«u», «v», «w», «a», «b»} :=
  @OAI.NumberTheory.Transcendence.SiteTower.Continuity.assemblyStep.{«u», «v», «w», «a», «b»}

theorem OAI.NumberTheory.Transcendence.EtLocalBC.assembled.{«u»} :
    OAI.NumberTheory.Transcendence.EtLocalBC.{«u»} :=
  @OAI.NumberTheory.Transcendence.EtLocalBC.assemblyStep.{«u»}
    (@OAI.NumberTheory.Transcendence.EtCoherence.assembled)
    (@OAI.NumberTheory.Transcendence.SiteTower.Continuity.assembled.{(0+1), (0+1), 0, «u», «u»})

theorem OAI.NumberTheory.Transcendence.EtIntegralBC.assembled.{«u»} :
    OAI.NumberTheory.Transcendence.EtIntegralBC.{«u»} :=
  @OAI.NumberTheory.Transcendence.EtIntegralBC.assemblyStep.{«u»}
    (@OAI.NumberTheory.Transcendence.EtLocalBC.assembled.{«u»})
    (@OAI.NumberTheory.Transcendence.EtLocalBC.assembled.{(max (0+1) «u»)})

theorem OAI.NumberTheory.Transcendence.EtRpushContinuous.assembled.{«u», «v»} :
    OAI.NumberTheory.Transcendence.EtRpushContinuous.{«u», «v»} :=
  @OAI.NumberTheory.Transcendence.EtRpushContinuous.assemblyStep.{«u», «v»}
    (@OAI.NumberTheory.Transcendence.EtLocalBC.assembled.{«u»})
    (@OAI.NumberTheory.Transcendence.SiteTower.Continuity.assembled.{(0+1), (0+1), «v», «u», «u»})

theorem OAI.NumberTheory.Transcendence.EtCompareDevissage.assembled.{«u», «v»} :
    OAI.NumberTheory.Transcendence.EtCompareDevissage.{«u», «v»} :=
  @OAI.NumberTheory.Transcendence.EtCompareDevissage.assemblyStep.{«u», «v»}
    (@OAI.NumberTheory.Transcendence.SiteTower.Continuity.assembled.{(0+1), (0+1), (max (0+1) «u»), (max (0+1) «u»), (max (0+1) «u»)})
    (@OAI.NumberTheory.Transcendence.SiteTower.Continuity.assembled.{(0+1), (0+1), 0, «u», «u»})
    (@OAI.NumberTheory.Transcendence.EtIntegralBC.assembled.{(max (0+1) «u»)})
    (@OAI.NumberTheory.Transcendence.EtRpushContinuous.assembled.{(max (0+1) «u»), (max (0+1) «u»)})

theorem OAI.NumberTheory.Transcendence.EtCompareChow.assembled.{«u», «v»} :
    OAI.NumberTheory.Transcendence.EtCompareChow.{«u», «v»} :=
  @OAI.NumberTheory.Transcendence.EtCompareChow.assemblyStep.{«u», «v»}
    (@OAI.NumberTheory.Transcendence.SiteTower.Continuity.assembled.{(0+1), (0+1), (max (0+1) «u»), (max (0+1) «u»), (max (0+1) «u»)})
    (@OAI.NumberTheory.Transcendence.EtRpushContinuous.assembled.{(max (0+1) «u»), (max (0+1) «u»)})
    (@OAI.NumberTheory.Transcendence.EtIntegralBC.assembled.{(max (0+1) «u»)})

theorem OAI.NumberTheory.Transcendence.StrictIntegral.assembled :
    OAI.NumberTheory.Transcendence.StrictIntegral :=
  @OAI.NumberTheory.Transcendence.StrictIntegral.assemblyStep

theorem OAI.NumberTheory.Transcendence.Deep.PBC.LineSpecialization.assembled.{«u»} :
    OAI.NumberTheory.Transcendence.Deep.PBC.LineSpecialization.{«u»} :=
  @OAI.NumberTheory.Transcendence.Deep.PBC.LineSpecialization.assemblyStep.{«u»}
    (@OAI.NumberTheory.Transcendence.StrictIntegral.assembled)
    (@OAI.NumberTheory.Transcendence.EtCoherence.assembled)
    (@OAI.NumberTheory.Transcendence.EtIntegralBC.assembled.{0})
    (@OAI.NumberTheory.Transcendence.EtIntegralBC.assembled.{«u»})
    (@OAI.NumberTheory.Transcendence.EtCompareDevissage.assembled.{«u», (0+1)})
    (@OAI.NumberTheory.Transcendence.SiteTower.Continuity.assembled.{(0+1), (0+1), 0, 0, 0})
    (@OAI.NumberTheory.Transcendence.SiteTower.Continuity.assembled.{(0+1), (0+1), 0, «u», «u»})
    (@OAI.NumberTheory.Transcendence.SiteTower.Continuity.assembled.{(0+1), (0+1), (max (0+1) «u»), (max (0+1) «u»), (max (0+1) «u»)})

theorem OAI.NumberTheory.Transcendence.EtProperBaseChange.assembled.{«u»} :
    OAI.NumberTheory.Transcendence.EtProperBaseChange.{«u»} :=
  @OAI.NumberTheory.Transcendence.Deep.PBC.assemblyStepPBC.{«u»}
    (@OAI.NumberTheory.Transcendence.EtCompareDevissage.assembled.{«u», (0+1)})
    (@OAI.NumberTheory.Transcendence.EtCompareChow.assembled.{«u», (0+1)})
    (@OAI.NumberTheory.Transcendence.EtIntegralBC.assembled.{(max (0+1) «u»)})
    (@OAI.NumberTheory.Transcendence.Deep.PBC.LineSpecialization.assembled.{(max (0+1) «u»)})
    (@OAI.NumberTheory.Transcendence.EtLocalBC.assembled.{(max (0+1) «u»)})
    (@OAI.NumberTheory.Transcendence.EtLocalBC.assembled.{«u»})
    (@OAI.NumberTheory.Transcendence.SiteTower.Continuity.assembled.{(0+1), (0+1), 0, «u», «u»})
    (@OAI.NumberTheory.Transcendence.SiteTower.Continuity.assembled.{(0+1), (0+1), (max (0+1) «u»), (max (0+1) «u»), (max (0+1) «u»)})

theorem OAI.NumberTheory.Transcendence.EtExcision.assembled.{«u»} :
    OAI.NumberTheory.Transcendence.EtExcision.{«u»} :=
  @OAI.NumberTheory.Transcendence.Et.assemblyStepExcision.{«u»}
    (@OAI.NumberTheory.Transcendence.EtProperBaseChange.assembled.{«u»})
    (@OAI.NumberTheory.Transcendence.EtIntegralBC.assembled.{«u»})

theorem OAI.NumberTheory.Transcendence.EtaleAnFacts.assembled :
    OAI.NumberTheory.Transcendence.EtaleAnFacts :=
  @OAI.NumberTheory.Transcendence.EtaleAnFacts.assemblyStep

theorem OAI.NumberTheory.Transcendence.EtBettiOneExists.assembled :
    OAI.NumberTheory.Transcendence.EtBettiOneExists :=
  @OAI.NumberTheory.Transcendence.EtBettiOneExists.assemblyStep
    (@OAI.NumberTheory.Transcendence.EtaleAnFacts.assembled)
    (@OAI.NumberTheory.Transcendence.ZigComparison.assembled)

theorem OAI.NumberTheory.Transcendence.EtHasLineSymbol.assembled :
    OAI.NumberTheory.Transcendence.EtHasLineSymbol :=
  @OAI.NumberTheory.Transcendence.EtHasLineSymbol.assemblyStep
    (@OAI.NumberTheory.Transcendence.EtBettiOneExists.assembled)

theorem OAI.NumberTheory.Transcendence.EtHasLineGenerator.assembled :
    OAI.NumberTheory.Transcendence.EtHasLineGenerator :=
  @OAI.NumberTheory.Transcendence.EtHasLineGenerator.assemblyStep
    (@OAI.NumberTheory.Transcendence.EtExcision.assembled.{0})
    (@OAI.NumberTheory.Transcendence.EtProperBaseChange.assembled.{0})
    (@OAI.NumberTheory.Transcendence.EtHasLineSymbol.assembled)

theorem OAI.NumberTheory.Transcendence.EtHomotopy.assembled :
    OAI.NumberTheory.Transcendence.EtHomotopy :=
  @OAI.NumberTheory.Transcendence.EtHomotopy.assemblyStep
    (@OAI.NumberTheory.Transcendence.EtIntegralBC.assembled.{(0+1)})
    (@OAI.NumberTheory.Transcendence.EtProperBaseChange.assembled.{0})
    (@OAI.NumberTheory.Transcendence.EtHasLineGenerator.assembled)

theorem OAI.NumberTheory.Transcendence.Analytic.Connectivity.assembled :
    OAI.NumberTheory.Transcendence.Analytic.Connectivity :=
  @OAI.NumberTheory.Transcendence.Analytic.Connectivity.assemblyStep

theorem OAI.NumberTheory.Transcendence.Curves.FreeLine.assembled :
    OAI.NumberTheory.Transcendence.Curves.FreeLine :=
  @OAI.NumberTheory.Transcendence.Curves.Bipartite.assemblyStepFreeLine

theorem OAI.NumberTheory.Transcendence.Curves.Kernel.SeparatorClaim.assembled.{«u»} :
    OAI.NumberTheory.Transcendence.Curves.Kernel.SeparatorClaim.{«u»} :=
  @OAI.NumberTheory.Transcendence.Curves.Kernel.SeparatorClaim.assemblyStep.{«u»}

theorem OAI.NumberTheory.Transcendence.Curves.Cover.RET.assembled :
    OAI.NumberTheory.Transcendence.Curves.Cover.RET :=
  @OAI.NumberTheory.Transcendence.Curves.Cover.RET.assemblyStep
    (@OAI.NumberTheory.Transcendence.Curves.FreeLine.assembled)
    (@OAI.NumberTheory.Transcendence.Curves.Kernel.SeparatorClaim.assembled.{0})

theorem OAI.NumberTheory.Transcendence.Curves.CurveCoord.assembled :
    OAI.NumberTheory.Transcendence.Curves.CurveCoord :=
  @OAI.NumberTheory.Transcendence.Curves.CurveCoord.assemblyStep

theorem OAI.NumberTheory.Transcendence.Curves.CurveTopo.assembled :
    OAI.NumberTheory.Transcendence.Curves.CurveTopo :=
  @OAI.NumberTheory.Transcendence.Curves.CurveTopo.assemblyStep
    (@OAI.NumberTheory.Transcendence.Curves.CurveCoord.assembled)

theorem OAI.NumberTheory.Transcendence.Curves.CurveKillOne.assembled :
    OAI.NumberTheory.Transcendence.Curves.CurveKillOne :=
  @OAI.NumberTheory.Transcendence.Curves.CurveKillOne.assemblyStep
    (@OAI.NumberTheory.Transcendence.Curves.Cover.RET.assembled)
    (@OAI.NumberTheory.Transcendence.Curves.CurveTopo.assembled)
    (@OAI.NumberTheory.Transcendence.Cell.HBFinite.assembled)

theorem OAI.NumberTheory.Transcendence.Curves.Shrinking.assembled :
    OAI.NumberTheory.Transcendence.Curves.Shrinking :=
  @OAI.NumberTheory.Transcendence.Curves.Shrinking.assemblyStep

theorem OAI.NumberTheory.Transcendence.Curves.CurveVanish.assembled :
    OAI.NumberTheory.Transcendence.Curves.CurveVanish :=
  @OAI.NumberTheory.Transcendence.Curves.CurveVanish.assemblyStep
    (@OAI.NumberTheory.Transcendence.Curves.CurveTopo.assembled)
    (@OAI.NumberTheory.Transcendence.Curves.Shrinking.assembled)

theorem OAI.NumberTheory.Transcendence.ArtinCurve.assembled :
    OAI.NumberTheory.Transcendence.ArtinCurve :=
  @OAI.NumberTheory.Transcendence.ArtinCurve.assemblyStep
    (@OAI.NumberTheory.Transcendence.Analytic.Connectivity.assembled)
    (@OAI.NumberTheory.Transcendence.Curves.CurveKillOne.assembled)
    (@OAI.NumberTheory.Transcendence.Curves.CurveVanish.assembled)
    (@OAI.NumberTheory.Transcendence.Betti.AnRegular.assembled)
    (@OAI.NumberTheory.Transcendence.TopSite.LocalSlice.assembled.{0, 0})

theorem OAI.NumberTheory.Transcendence.ArtinProper.assembled.{«u»} :
    OAI.NumberTheory.Transcendence.ArtinProper.{«u»} :=
  @OAI.NumberTheory.Transcendence.ArtinProper.assemblyStep.{«u»}
    (@OAI.NumberTheory.Transcendence.ArtinCurve.assembled)
    (@OAI.NumberTheory.Transcendence.EtProperBaseChange.assembled.{0})
    (@OAI.NumberTheory.Transcendence.EtProperBaseChange.assembled.{«u»})
    (@OAI.NumberTheory.Transcendence.EtProperBaseChange.assembled.{(max (0+1) «u»)})
    (@OAI.NumberTheory.Transcendence.EtCompareDevissage.assembled.{(max (0+1) «u»), 0})
    (@OAI.NumberTheory.Transcendence.EtCompareDevissage.assembled.{«u», 0})
    (@OAI.NumberTheory.Transcendence.EtCompareChow.assembled.{«u», 0})

theorem OAI.NumberTheory.Transcendence.ArtinComparison.assembled :
    OAI.NumberTheory.Transcendence.ArtinComparison :=
  @OAI.NumberTheory.Transcendence.ArtinComparison.assemblyStep
    (@OAI.NumberTheory.Transcendence.SchFTInduction.assembled)
    (@OAI.NumberTheory.Transcendence.EtHomotopy.assembled)
    (@OAI.NumberTheory.Transcendence.EtExcision.assembled.{0})
    (@OAI.NumberTheory.Transcendence.Betti.AnRegular.assembled)
    (@OAI.NumberTheory.Transcendence.BettiExcision.assembled)
    (@OAI.NumberTheory.Transcendence.EtaleAnFacts.assembled)
    (@OAI.NumberTheory.Transcendence.ArtinProper.assembled.{0})

theorem OAI.NumberTheory.Transcendence.ArtinKit.assembled :
    OAI.NumberTheory.Transcendence.ArtinKit :=
  @OAI.NumberTheory.Transcendence.ArtinKit.assemblyStep
    (@OAI.NumberTheory.Transcendence.ArtinComparison.assembled)
    (@OAI.NumberTheory.Transcendence.ZigComparison.assembled)
    (@OAI.NumberTheory.Transcendence.EtaleAnFacts.assembled)
    (@OAI.NumberTheory.Transcendence.Cell.HBFinite.assembled)
