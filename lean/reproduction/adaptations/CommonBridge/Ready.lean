module
public import OAI.NumberTheory.Transcendence.Arith.Geometry.Transference
public import OAI.NumberTheory.Transcendence.Compiler.Core.Pack
public import OAI.NumberTheory.Transcendence.Compiler.Recipe.Proof
public import OAI.NumberTheory.Transcendence.Compiler.Slots.Proof
public import OAI.NumberTheory.Transcendence.Curves.Localization.Carrier
public import OAI.NumberTheory.Transcendence.Curves.Localization.Packet
public import OAI.NumberTheory.Transcendence.Curves.Localization.Trace
public import OAI.NumberTheory.Transcendence.Curves.Taylor.SpectralProof
public import OAI.NumberTheory.Transcendence.MumfordTate.E.Common
public import OAI.NumberTheory.Transcendence.MumfordTate.E.OrbitTheorem
public import OAI.NumberTheory.Transcendence.MumfordTate.L.ArchProof
public import OAI.NumberTheory.Transcendence.MumfordTate.L.JetProof
public import OAI.NumberTheory.Transcendence.MumfordTate.L.SlotProof
public import OAI.NumberTheory.Transcendence.MumfordTate.L.Split
public import OAI.NumberTheory.Transcendence.MumfordTate.L.Stage
public import OAI.NumberTheory.Transcendence.MumfordTate.L.WholeProof
public import OAI.NumberTheory.Transcendence.Tensor.Diagonal.DiskPanel
public import OAI.NumberTheory.Transcendence.Tensor.Diagonal.DiskRouting
public import OAI.NumberTheory.Transcendence.Tensor.Diagonal.Final
public import OAI.NumberTheory.Transcendence.Tensor.Diagonal.GrammarStep
public import OAI.NumberTheory.Transcendence.Tensor.Diagonal.HostSimulate
public import OAI.NumberTheory.Transcendence.Tensor.Diagonal.PatchFinish
public import OAI.NumberTheory.Transcendence.Tensor.Diagonal.PhaseA
public import OAI.NumberTheory.Transcendence.Tensor.Diagonal.PhaseBOutput
public import OAI.NumberTheory.Transcendence.Tensor.Diagonal.SeparatorConstruction
public import OAI.NumberTheory.Transcendence.Tensor.Diagonal.SeparatorMeso
public import OAI.NumberTheory.Transcendence.Tensor.Diagonal.SeparatorNumeric
public import OAI.NumberTheory.Transcendence.Tensor.Diagonal.SeparatorTree
public import OAI.NumberTheory.Transcendence.Tensor.Dual.Multiplicity
public import OAI.NumberTheory.Transcendence.Tensor.Robust.Final
public import OAI.NumberTheory.Transcendence.Tensor.Sensor.Core
public import OAI.NumberTheory.Transcendence.Tensor.Sensor.Principle
public import OAI.NumberTheory.Transcendence.Tensor.Sensor.Transfer
public import OAI.NumberTheory.Transcendence.Tensor.Tropical.Crossing
public import OAI.NumberTheory.Transcendence.Tensor.WireGeometry.Crossing
public import OAI.NumberTheory.Transcendence.Tensor.WireGeometry.Kirsz

public section

theorem OAI.NumberTheory.Transcendence.Arith.TransferLaws.assembled :
    OAI.NumberTheory.Transcendence.Arith.TransferLaws :=
  @OAI.NumberTheory.Transcendence.Arith.TransferLaws.assemblyStep

theorem OAI.NumberTheory.Transcendence.Tensor.WireGeometry.PriceGeometry.assembled :
    OAI.NumberTheory.Transcendence.Tensor.WireGeometry.PriceGeometry :=
  @OAI.NumberTheory.Transcendence.Tensor.WireGeometry.PriceGeometry.assemblyStep

theorem OAI.NumberTheory.Transcendence.Tensor.WireGeometry.MetricResults.assembled :
    OAI.NumberTheory.Transcendence.Tensor.WireGeometry.MetricResults :=
  @OAI.NumberTheory.Transcendence.Tensor.WireGeometry.MetricResults.assemblyStep

theorem OAI.NumberTheory.Transcendence.Tensor.Diagonal.HostDiagonal.assembled :
    OAI.NumberTheory.Transcendence.Tensor.Diagonal.HostDiagonal :=
  @OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.assemblyStep

theorem OAI.NumberTheory.Transcendence.Tensor.Diagonal.CrossingImpliesPatch.assembled :
    OAI.NumberTheory.Transcendence.Tensor.Diagonal.CrossingImpliesPatch :=
  @OAI.NumberTheory.Transcendence.Tensor.Diagonal.CrossingImpliesPatch.assemblyStep

theorem OAI.NumberTheory.Transcendence.Tensor.Diagonal.HasNames.assembled :
    OAI.NumberTheory.Transcendence.Tensor.Diagonal.HasNames :=
  @OAI.NumberTheory.Transcendence.Tensor.Diagonal.HasNames.assemblyStep

theorem OAI.NumberTheory.Transcendence.Tensor.Diagonal.HasPanelCert.assembled :
    OAI.NumberTheory.Transcendence.Tensor.Diagonal.HasPanelCert :=
  @OAI.NumberTheory.Transcendence.Tensor.Diagonal.HasPanelCert.assemblyStep
    (@OAI.NumberTheory.Transcendence.Tensor.Diagonal.HasNames.assembled)

theorem OAI.NumberTheory.Transcendence.Tensor.Diagonal.HasOpenLift.assembled :
    OAI.NumberTheory.Transcendence.Tensor.Diagonal.HasOpenLift :=
  @OAI.NumberTheory.Transcendence.Tensor.Diagonal.HasOpenLift.assemblyStep

theorem OAI.NumberTheory.Transcendence.Tensor.Diagonal.SparseGenus.assembled :
    OAI.NumberTheory.Transcendence.Tensor.Diagonal.SparseGenus :=
  @OAI.NumberTheory.Transcendence.Tensor.Diagonal.SparseGenus.assemblyStep

theorem OAI.NumberTheory.Transcendence.Tensor.Diagonal.HasSeparator.assembled :
    OAI.NumberTheory.Transcendence.Tensor.Diagonal.HasSeparator :=
  @OAI.NumberTheory.Transcendence.Tensor.Diagonal.HasSeparator.assemblyStep

theorem OAI.NumberTheory.Transcendence.Tensor.Diagonal.PatchImpliesCompression.assembled :
    OAI.NumberTheory.Transcendence.Tensor.Diagonal.PatchImpliesCompression :=
  @OAI.NumberTheory.Transcendence.Tensor.Diagonal.PatchImpliesCompression.assemblyStep
    (@OAI.NumberTheory.Transcendence.Tensor.Diagonal.HasPanelCert.assembled)
    (@OAI.NumberTheory.Transcendence.Tensor.Diagonal.HasOpenLift.assembled)
    (@OAI.NumberTheory.Transcendence.Tensor.Diagonal.SparseGenus.assembled)
    (@OAI.NumberTheory.Transcendence.Tensor.Diagonal.HasSeparator.assembled)

theorem OAI.NumberTheory.Transcendence.Tensor.Diagonal.Graded.Numeric.assembled :
    OAI.NumberTheory.Transcendence.Tensor.Diagonal.Graded.Numeric :=
  @OAI.NumberTheory.Transcendence.Tensor.Diagonal.Graded.Numeric.assemblyStep

theorem OAI.NumberTheory.Transcendence.Tensor.Diagonal.HasMeso.assembled :
    OAI.NumberTheory.Transcendence.Tensor.Diagonal.HasMeso :=
  @OAI.NumberTheory.Transcendence.Tensor.Diagonal.HasMeso.assemblyStep
    (@OAI.NumberTheory.Transcendence.Tensor.Diagonal.Graded.Numeric.assembled)

theorem OAI.NumberTheory.Transcendence.Tensor.Diagonal.CompressionImpliesPhaseA.assembled :
    OAI.NumberTheory.Transcendence.Tensor.Diagonal.CompressionImpliesPhaseA :=
  @OAI.NumberTheory.Transcendence.Tensor.Diagonal.CompressionImpliesPhaseA.assemblyStep
    (@OAI.NumberTheory.Transcendence.Tensor.Diagonal.SparseGenus.assembled)
    (@OAI.NumberTheory.Transcendence.Tensor.Diagonal.HasMeso.assembled)

theorem OAI.NumberTheory.Transcendence.Tensor.Diagonal.CompressionImpliesPhaseB.assembled :
    OAI.NumberTheory.Transcendence.Tensor.Diagonal.CompressionImpliesPhaseB :=
  @OAI.NumberTheory.Transcendence.Tensor.Diagonal.Recut.assemblyStep

theorem OAI.NumberTheory.Transcendence.Tensor.Diagonal.NoCrossing.assembled :
    OAI.NumberTheory.Transcendence.Tensor.Diagonal.NoCrossing :=
  @OAI.NumberTheory.Transcendence.Tensor.Diagonal.NoCrossing.assemblyStep
    (@OAI.NumberTheory.Transcendence.Tensor.Diagonal.HostDiagonal.assembled)
    (@OAI.NumberTheory.Transcendence.Tensor.Diagonal.CrossingImpliesPatch.assembled)
    (@OAI.NumberTheory.Transcendence.Tensor.Diagonal.PatchImpliesCompression.assembled)
    (@OAI.NumberTheory.Transcendence.Tensor.Diagonal.CompressionImpliesPhaseA.assembled)
    (@OAI.NumberTheory.Transcendence.Tensor.Diagonal.CompressionImpliesPhaseB.assembled)

theorem OAI.NumberTheory.Transcendence.Tensor.BlockObstruction.assembled :
    OAI.NumberTheory.Transcendence.Tensor.BlockObstruction :=
  @OAI.NumberTheory.Transcendence.Tensor.Tropical.assemblyStepBlock
    (@OAI.NumberTheory.Transcendence.Tensor.WireGeometry.PriceGeometry.assembled)
    (@OAI.NumberTheory.Transcendence.Tensor.WireGeometry.MetricResults.assembled)
    (@OAI.NumberTheory.Transcendence.Tensor.Diagonal.NoCrossing.assembled)

theorem OAI.NumberTheory.Transcendence.Tensor.RobustPrice.assembled :
    OAI.NumberTheory.Transcendence.Tensor.RobustPrice :=
  @OAI.NumberTheory.Transcendence.Tensor.RobustPrice.assemblyStep
    (@OAI.NumberTheory.Transcendence.Tensor.BlockObstruction.assembled)

theorem OAI.NumberTheory.Transcendence.Tensor.Dual.LaurentMultiplicity.assembled :
    OAI.NumberTheory.Transcendence.Tensor.Dual.LaurentMultiplicity :=
  @OAI.NumberTheory.Transcendence.Tensor.Dual.LaurentMultiplicity.assemblyStep
    (@OAI.NumberTheory.Transcendence.Arith.TransferLaws.assembled)
    (@OAI.NumberTheory.Transcendence.Tensor.RobustPrice.assembled)

theorem OAI.NumberTheory.Transcendence.Tensor.Sensor.SensorCore.assembled :
    OAI.NumberTheory.Transcendence.Tensor.Sensor.SensorCore :=
  @OAI.NumberTheory.Transcendence.Tensor.Sensor.SensorCore.assemblyStep
    (@OAI.NumberTheory.Transcendence.Tensor.Dual.LaurentMultiplicity.assembled)

theorem OAI.NumberTheory.Transcendence.Tensor.Sensor.SensorStrong.assembled :
    OAI.NumberTheory.Transcendence.Tensor.Sensor.SensorStrong :=
  @OAI.NumberTheory.Transcendence.Tensor.Sensor.SensorStrong.assemblyStep
    (@OAI.NumberTheory.Transcendence.Tensor.Sensor.SensorCore.assembled)

theorem OAI.NumberTheory.Transcendence.Tensor.Sensor.SensorPrinciple.assembled :
    OAI.NumberTheory.Transcendence.Tensor.Sensor.SensorPrinciple :=
  @OAI.NumberTheory.Transcendence.Tensor.Sensor.SensorPrinciple.assemblyStep
    (@OAI.NumberTheory.Transcendence.Tensor.Sensor.SensorStrong.assembled)

theorem OAI.NumberTheory.Transcendence.Compiler.Principle.assembled :
    OAI.NumberTheory.Transcendence.Compiler.Principle :=
  @OAI.NumberTheory.Transcendence.Compiler.Principle.assemblyStep
    (@OAI.NumberTheory.Transcendence.Tensor.Sensor.SensorPrinciple.assembled)

theorem OAI.NumberTheory.Transcendence.Compiler.Slots.PackingPrinciple.assembled :
    OAI.NumberTheory.Transcendence.Compiler.Slots.PackingPrinciple :=
  @OAI.NumberTheory.Transcendence.Compiler.Slots.PackingPrinciple.assemblyStep
    (@OAI.NumberTheory.Transcendence.Compiler.Principle.assembled)

theorem OAI.NumberTheory.Transcendence.Curves.Cover.SpectralKit.assembled :
    OAI.NumberTheory.Transcendence.Curves.Cover.SpectralKit :=
  @OAI.NumberTheory.Transcendence.Curves.Cover.SpectralKit.assemblyStep

theorem OAI.NumberTheory.Transcendence.MumfordTate.L.MatricesTheorem.assembled :
    OAI.NumberTheory.Transcendence.MumfordTate.L.MatricesTheorem :=
  @OAI.NumberTheory.Transcendence.MumfordTate.L.MatricesTheorem.assemblyStep

theorem OAI.NumberTheory.Transcendence.MumfordTate.L.WholeTheorem.assembled :
    OAI.NumberTheory.Transcendence.MumfordTate.L.WholeTheorem :=
  @OAI.NumberTheory.Transcendence.MumfordTate.L.WholeTheorem.assemblyStep
    (@OAI.NumberTheory.Transcendence.Curves.Cover.SpectralKit.assembled)
    (@OAI.NumberTheory.Transcendence.MumfordTate.L.MatricesTheorem.assembled)

theorem OAI.NumberTheory.Transcendence.MumfordTate.L.BlockTheorem.assembled :
    OAI.NumberTheory.Transcendence.MumfordTate.L.BlockTheorem :=
  @OAI.NumberTheory.Transcendence.MumfordTate.L.BlockTheorem.assemblyStep
    (@OAI.NumberTheory.Transcendence.MumfordTate.L.WholeTheorem.assembled)
    (@OAI.NumberTheory.Transcendence.MumfordTate.L.MatricesTheorem.assembled)

theorem OAI.NumberTheory.Transcendence.Curves.Kernel.CarrierClaim.assembled :
    OAI.NumberTheory.Transcendence.Curves.Kernel.CarrierClaim :=
  @OAI.NumberTheory.Transcendence.Curves.Kernel.CarrierClaim.assemblyStep

theorem OAI.NumberTheory.Transcendence.Curves.Kernel.KernelClaim.assembled :
    OAI.NumberTheory.Transcendence.Curves.Kernel.KernelClaim :=
  @OAI.NumberTheory.Transcendence.Curves.Kernel.KernelClaim.assemblyStep
    (@OAI.NumberTheory.Transcendence.Curves.Kernel.CarrierClaim.assembled)

theorem OAI.NumberTheory.Transcendence.Curves.Kernel.ModerateClaim.assembled :
    OAI.NumberTheory.Transcendence.Curves.Kernel.ModerateClaim :=
  @OAI.NumberTheory.Transcendence.Curves.Kernel.ModerateClaim.assemblyStep

theorem OAI.NumberTheory.Transcendence.MumfordTate.L.JetTheorem.assembled :
    OAI.NumberTheory.Transcendence.MumfordTate.L.JetTheorem :=
  @OAI.NumberTheory.Transcendence.MumfordTate.L.JetTheorem.assemblyStep
    (@OAI.NumberTheory.Transcendence.Curves.Kernel.CarrierClaim.assembled)
    (@OAI.NumberTheory.Transcendence.Curves.Kernel.KernelClaim.assembled)
    (@OAI.NumberTheory.Transcendence.Curves.Kernel.ModerateClaim.assembled)

theorem OAI.NumberTheory.Transcendence.Compiler.HasRecipes.assembled :
    OAI.NumberTheory.Transcendence.Compiler.HasRecipes :=
  @OAI.NumberTheory.Transcendence.Compiler.HasRecipes.assemblyStep

theorem OAI.NumberTheory.Transcendence.MumfordTate.L.SlotTheorem.assembled :
    OAI.NumberTheory.Transcendence.MumfordTate.L.SlotTheorem :=
  @OAI.NumberTheory.Transcendence.MumfordTate.L.SlotTheorem.assemblyStep
    (@OAI.NumberTheory.Transcendence.MumfordTate.L.JetTheorem.assembled)
    (@OAI.NumberTheory.Transcendence.Curves.Kernel.CarrierClaim.assembled)
    (@OAI.NumberTheory.Transcendence.Compiler.HasRecipes.assembled)

theorem OAI.NumberTheory.Transcendence.MumfordTate.L.Arch.Claim.assembled :
    OAI.NumberTheory.Transcendence.MumfordTate.L.Arch.Claim :=
  @OAI.NumberTheory.Transcendence.MumfordTate.L.Arch.Claim.assemblyStep
    (@OAI.NumberTheory.Transcendence.Compiler.Slots.PackingPrinciple.assembled)
    (@OAI.NumberTheory.Transcendence.MumfordTate.L.BlockTheorem.assembled)
    (@OAI.NumberTheory.Transcendence.MumfordTate.L.SlotTheorem.assembled)

theorem OAI.NumberTheory.Transcendence.MumfordTate.L.ComplexityTheorem.assembled :
    OAI.NumberTheory.Transcendence.MumfordTate.L.ComplexityTheorem :=
  @OAI.NumberTheory.Transcendence.MumfordTate.L.ComplexityTheorem.assemblyStep
    (@OAI.NumberTheory.Transcendence.Curves.Kernel.CarrierClaim.assembled)

theorem OAI.NumberTheory.Transcendence.MumfordTate.E.MeasuredOrbit.assembled :
    OAI.NumberTheory.Transcendence.MumfordTate.E.MeasuredOrbit :=
  @OAI.NumberTheory.Transcendence.MumfordTate.E.MeasuredOrbit.assemblyStep
    (@OAI.NumberTheory.Transcendence.MumfordTate.L.Arch.Claim.assembled)
    (@OAI.NumberTheory.Transcendence.MumfordTate.L.ComplexityTheorem.assembled)

theorem OAI.NumberTheory.Transcendence.MumfordTate.E.EtOrbitTheorem.assembled :
    OAI.NumberTheory.Transcendence.MumfordTate.E.EtOrbitTheorem :=
  @OAI.NumberTheory.Transcendence.MumfordTate.E.EtOrbitTheorem.assemblyStep
    (@OAI.NumberTheory.Transcendence.MumfordTate.E.MeasuredOrbit.assembled)

theorem OAI.NumberTheory.Transcendence.MumfordTate.E.CommonTheorem.assembled :
    OAI.NumberTheory.Transcendence.MumfordTate.E.CommonTheorem :=
  @OAI.NumberTheory.Transcendence.MumfordTate.E.CommonTheorem.assemblyStep
    (@OAI.NumberTheory.Transcendence.MumfordTate.E.EtOrbitTheorem.assembled)
