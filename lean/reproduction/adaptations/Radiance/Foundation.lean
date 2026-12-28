module
public import ComparisonBridge.Full
public import OAI.NumberTheory.Transcendence.Groups.Structure.Levi
public import OAI.NumberTheory.Transcendence.PeriodRelations.Premeasurement.Reachability
public import OAI.NumberTheory.Transcendence.PeriodRelations.FinitePlaces.Skeleton.Existence
public import OAI.NumberTheory.Transcendence.PeriodRelations.FinitePlaces.Skeleton.ThinPullback
public import OAI.NumberTheory.Transcendence.PeriodRelations.Marked.CellCover
public import OAI.NumberTheory.Transcendence.PeriodRelations.Marked.WeightReduction

/-! Geometric sources. Assembly terms extracted from the pinned ChernClasses,
MarkedCovers, PeriodDetection and HilbertFunctions modules. -/
public section
namespace OAI.NumberTheory.Transcendence

theorem Groups.StructureTheory.assembled : Groups.StructureTheory :=
  @Groups.StructureTheory.assemblyStep

theorem PeriodRelations.FinitePlaces.Skeleton.ThinPull.assembled :
    PeriodRelations.FinitePlaces.Skeleton.ThinPull :=
  @PeriodRelations.FinitePlaces.Skeleton.ThinPull.assemblyStep
    (@Geo.Comparison.assembled)

theorem PeriodRelations.FinitePlaces.Skeleton.Covered.assembled :
    PeriodRelations.FinitePlaces.Skeleton.Covered :=
  @PeriodRelations.FinitePlaces.Skeleton.Covered.assemblyStep
    (@BettiExcision.assembled)
    (@Resolution.assembled)
    (@Refine.SmoothAffineResolution.assembled)
    (@WeakLefschetz.Boundary.assembled)
    (@PeriodRelations.FinitePlaces.Skeleton.ThinPull.assembled)


theorem PeriodRelations.Marked.FullCover.holds :
    PeriodRelations.Marked.FullCover :=
  @PeriodRelations.Marked.FullCover.assemblyStep
    (@PeriodRelations.FinitePlaces.Skeleton.Covered.assembled)

theorem PeriodRelations.Premeasurement.Affine.AllReachable.holds :
    PeriodRelations.Premeasurement.Affine.AllReachable :=
  @PeriodRelations.Premeasurement.Affine.AllReachable.of_hypotheses
    (@Cell.HBFinite.assembled)
    (@Cell.KunB.assembled)
    (@Resolution.assembled)
    (@Betti.AnRegular.assembled)
    (@Betti.Poincare.assembled)
    (@TopAffine.PairInduction.assembled)
    (@TopAffine.SuspensionTransfer.assembled)
    (@TopAffine.SuspensionModel.assembled)
    (@WeakLefschetz.Affine.assembled)
    (@PeriodRelations.Marked.FullCover.holds)

theorem PeriodRelations.Premeasurement.Harvest.holds :
    PeriodRelations.Premeasurement.Harvest :=
  @PeriodRelations.Premeasurement.Affine.proveHarvest
    (@Cell.HBFinite.assembled)
    (@Cell.KunB.assembled)
    (@Resolution.assembled)
    (@WeakLefschetz.Affine.assembled)
    (@WeakLefschetz.Slice.assembled)
    (@TopAffine.SuspensionTransfer.assembled)
    (@TopAffine.SuspensionModel.assembled)
    (@PeriodRelations.Premeasurement.Affine.AllReachable.holds)

theorem PeriodRelations.Marked.GenericSources.holds :
    PeriodRelations.Marked.GenericSources :=
  @PeriodRelations.Marked.GenericSources.of_hypotheses
    (@Betti.AnRegular.assembled)
    (@Betti.Poincare.assembled)
    (@Cell.KunB.assembled)
    (@Cube.BettiPair.assembled)
    (@MumfordTate.ArchTateTheory.assembled)
    (@Geo.Mixed.assembled)
    (@MumfordTate.HodgePolar.assembled)
    (@PeriodRelations.Premeasurement.Harvest.holds)

end OAI.NumberTheory.Transcendence
