module
public import FixedBridge.Ready
public import OAI.NumberTheory.Transcendence.Geo.Affine.WLCompact
public import OAI.NumberTheory.Transcendence.Geo.Analytic.DrCmpProof
public import OAI.NumberTheory.Transcendence.Geo.Betti.ProjectiveProof
public import OAI.NumberTheory.Transcendence.Geo.Betti.ZonePD
public import OAI.NumberTheory.Transcendence.Geo.Betti.ZonePurity
public import OAI.NumberTheory.Transcendence.Geo.Betti.ZoneSupport
public import OAI.NumberTheory.Transcendence.Geo.Betti.ZoneTrace
public import OAI.NumberTheory.Transcendence.Geo.Kahler.HodgePolarProof
public import OAI.NumberTheory.Transcendence.Geo.Kahler.PolarProof
public import OAI.NumberTheory.Transcendence.MumfordTate.Realization.ArchTheoryProof
public import OAI.NumberTheory.Transcendence.MumfordTate.Realization.ForgetToQ
public import OAI.NumberTheory.Transcendence.MumfordTate.Realization.FrameMixed
public import OAI.NumberTheory.Transcendence.MumfordTate.Realization.PeriodCross

public section

theorem OAI.NumberTheory.Transcendence.MumfordTate.FrameMixed.assembledFromMixed (hMixed : OAI.NumberTheory.Transcendence.Geo.Mixed) :
    OAI.NumberTheory.Transcendence.MumfordTate.FrameMixed :=
  @OAI.NumberTheory.Transcendence.MumfordTate.FrameMixed.assemblyStep
    (hMixed)

theorem OAI.NumberTheory.Transcendence.MumfordTate.EmptyNatural.assembled :
    OAI.NumberTheory.Transcendence.MumfordTate.EmptyNatural :=
  @OAI.NumberTheory.Transcendence.MumfordTate.EmptyNatural.assemblyStep
    (@OAI.NumberTheory.Transcendence.Geo.Comparison.assembled)

theorem OAI.NumberTheory.Transcendence.Cell.ForgetToQ.assembled :
    OAI.NumberTheory.Transcendence.Cell.ForgetToQ :=
  @OAI.NumberTheory.Transcendence.Cell.ForgetToQ.assemblyStep
    (@OAI.NumberTheory.Transcendence.Spread.BasicFacts.assembled.{0})

theorem OAI.NumberTheory.Transcendence.MumfordTate.ArchTheory.assembledFromMixed (hMixed : OAI.NumberTheory.Transcendence.Geo.Mixed) :
    OAI.NumberTheory.Transcendence.MumfordTate.ArchTheory :=
  @OAI.NumberTheory.Transcendence.MumfordTate.ArchTheory.assemblyStep
    (@OAI.NumberTheory.Transcendence.MumfordTate.FrameMixed.assembledFromMixed hMixed)
    (@OAI.NumberTheory.Transcendence.MumfordTate.EmptyNatural.assembled)
    (@OAI.NumberTheory.Transcendence.Cell.ForgetToQ.assembled)

theorem OAI.NumberTheory.Transcendence.Analytic.SmoothResolution.assembled :
    OAI.NumberTheory.Transcendence.Analytic.SmoothResolution :=
  @OAI.NumberTheory.Transcendence.Analytic.SmoothResolution.assemblyStep

theorem OAI.NumberTheory.Transcendence.Analytic.DrCmp.assembled :
    OAI.NumberTheory.Transcendence.Analytic.DrCmp :=
  @OAI.NumberTheory.Transcendence.Analytic.DrCmp.assemblyStep
    (@OAI.NumberTheory.Transcendence.Analytic.SmoothResolution.assembled)

theorem OAI.NumberTheory.Transcendence.Betti.Purity.assembled :
    OAI.NumberTheory.Transcendence.Betti.Purity :=
  @OAI.NumberTheory.Transcendence.Betti.Purity.assemblyStep

theorem OAI.NumberTheory.Transcendence.Betti.TracePurity.assembled :
    OAI.NumberTheory.Transcendence.Betti.TracePurity :=
  @OAI.NumberTheory.Transcendence.Betti.TracePurity.assemblyStep
    (@OAI.NumberTheory.Transcendence.Betti.Purity.assembled)

theorem OAI.NumberTheory.Transcendence.Betti.SupportProducts.assembled :
    OAI.NumberTheory.Transcendence.Betti.SupportProducts :=
  @OAI.NumberTheory.Transcendence.Betti.SupportProducts.assemblyStep

theorem OAI.NumberTheory.Transcendence.Betti.Poincare.assembled :
    OAI.NumberTheory.Transcendence.Betti.Poincare :=
  @OAI.NumberTheory.Transcendence.Betti.Poincare.assemblyStep
    (@OAI.NumberTheory.Transcendence.Betti.TracePurity.assembled)
    (@OAI.NumberTheory.Transcendence.Betti.Purity.assembled)
    (@OAI.NumberTheory.Transcendence.Betti.SupportProducts.assembled)

theorem OAI.NumberTheory.Transcendence.Betti.PDContract.assembled :
    OAI.NumberTheory.Transcendence.Betti.PDContract :=
  @OAI.NumberTheory.Transcendence.Betti.PDContract.assemblyStep
    (@OAI.NumberTheory.Transcendence.Betti.Poincare.assembled)
    (@OAI.NumberTheory.Transcendence.Betti.AnRegular.assembled)

theorem OAI.NumberTheory.Transcendence.Betti.ProjectiveRanks.assembled :
    OAI.NumberTheory.Transcendence.Betti.ProjectiveRanks :=
  @OAI.NumberTheory.Transcendence.Betti.ProjectiveRanks.assemblyStep
    (@OAI.NumberTheory.Transcendence.Betti.PDContract.assembled)

theorem OAI.NumberTheory.Transcendence.Betti.PolarFromWeil.assembled :
    OAI.NumberTheory.Transcendence.Betti.PolarFromWeil :=
  @OAI.NumberTheory.Transcendence.Betti.PolarFromWeil.assemblyStep
    (@OAI.NumberTheory.Transcendence.Analytic.DrCmp.assembled)
    (@OAI.NumberTheory.Transcendence.Cell.HBFinite.assembled)
    (@OAI.NumberTheory.Transcendence.Betti.ProjectiveRanks.assembled)

theorem OAI.NumberTheory.Transcendence.MumfordTate.HodgePolar.assembledFromMixed (hMixed : OAI.NumberTheory.Transcendence.Geo.Mixed) :
    OAI.NumberTheory.Transcendence.MumfordTate.HodgePolar :=
  @OAI.NumberTheory.Transcendence.MumfordTate.HodgePolar.assemblyStep
    (hMixed)
    (@OAI.NumberTheory.Transcendence.Analytic.SmoothResolution.assembled)
    (@OAI.NumberTheory.Transcendence.Analytic.FilteredComparison.assembled)
    (@OAI.NumberTheory.Transcendence.Betti.AnRegular.assembled)
    (@OAI.NumberTheory.Transcendence.MumfordTate.ArchTheory.assembledFromMixed hMixed)
    (@OAI.NumberTheory.Transcendence.Betti.PolarFromWeil.assembled)
    (@OAI.NumberTheory.Transcendence.Betti.ProjectiveRanks.assembled)

