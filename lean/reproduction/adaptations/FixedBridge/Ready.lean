module
public import CommonBridge.Ready
public import EtaleBridge.Artin
public import OAI.NumberTheory.Transcendence.Arith.Gauge.Minkowski
public import OAI.NumberTheory.Transcendence.Arith.Geometry.ClipBoth
public import OAI.NumberTheory.Transcendence.Arith.Geometry.Transference
public import OAI.NumberTheory.Transcendence.Compiler.Core.Pack
public import OAI.NumberTheory.Transcendence.Compiler.Recipe.Proof
public import OAI.NumberTheory.Transcendence.Compiler.Slots.Proof
public import OAI.NumberTheory.Transcendence.Curves.Localization.Carrier
public import OAI.NumberTheory.Transcendence.Curves.Localization.Packet
public import OAI.NumberTheory.Transcendence.Curves.Localization.Trace
public import OAI.NumberTheory.Transcendence.Curves.RCost.Bridges
public import OAI.NumberTheory.Transcendence.Curves.RCost.Height
public import OAI.NumberTheory.Transcendence.Curves.RCost.StandardMany
public import OAI.NumberTheory.Transcendence.Curves.Taylor.SpectralProof
public import OAI.NumberTheory.Transcendence.Curves.Taylor.WindowProof
public import OAI.NumberTheory.Transcendence.Deep.RZ.Elementary
public import OAI.NumberTheory.Transcendence.Deep.RZ.Rigidity
public import OAI.NumberTheory.Transcendence.Deep.RZ.RigidityProof
public import OAI.NumberTheory.Transcendence.Deep.Vertical.Coordinate
public import OAI.NumberTheory.Transcendence.Deep.Vertical.Provision
public import OAI.NumberTheory.Transcendence.Geo.QC.DirectImage
public import OAI.NumberTheory.Transcendence.Geo.Topos.ContinuityProof
public import OAI.NumberTheory.Transcendence.MumfordTate.B.Clash
public import OAI.NumberTheory.Transcendence.MumfordTate.B.HeightEstimate
public import OAI.NumberTheory.Transcendence.MumfordTate.B.PacketBegin
public import OAI.NumberTheory.Transcendence.MumfordTate.B.PacketConclusion
public import OAI.NumberTheory.Transcendence.MumfordTate.B.PacketDispatch
public import OAI.NumberTheory.Transcendence.MumfordTate.B.PacketSend
public import OAI.NumberTheory.Transcendence.MumfordTate.B.PacketService
public import OAI.NumberTheory.Transcendence.MumfordTate.L.Compile
public import OAI.NumberTheory.Transcendence.MumfordTate.L.JetProof
public import OAI.NumberTheory.Transcendence.MumfordTate.L.SlotProof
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

theorem OAI.NumberTheory.Transcendence.Curves.Cover.WindowKit.assembled :
    OAI.NumberTheory.Transcendence.Curves.Cover.WindowKit :=
  @OAI.NumberTheory.Transcendence.Curves.Cover.WindowKit.assemblyStep
    (@OAI.NumberTheory.Transcendence.Curves.Cover.SpectralKit.assembled)

theorem OAI.NumberTheory.Transcendence.Curves.RCost.DetCost.assembled :
    OAI.NumberTheory.Transcendence.Curves.RCost.DetCost :=
  @OAI.NumberTheory.Transcendence.Curves.RCost.Short.assemblyStepHeight
    (@OAI.NumberTheory.Transcendence.Curves.Cover.WindowKit.assembled)

theorem OAI.NumberTheory.Transcendence.Arith.Gauge.MinkowskiLaws.assembled.{«u», «v»} :
    OAI.NumberTheory.Transcendence.Arith.Gauge.MinkowskiLaws.{«u», «v»} :=
  @OAI.NumberTheory.Transcendence.Arith.Gauge.MinkowskiLaws.assemblyStep.{«u», «v»}

theorem OAI.NumberTheory.Transcendence.Curves.RCost.Standard.assembled :
    OAI.NumberTheory.Transcendence.Curves.RCost.Standard :=
  @OAI.NumberTheory.Transcendence.Curves.RCost.Standard.assemblyStep
    (@OAI.NumberTheory.Transcendence.Curves.Cover.SpectralKit.assembled)
    (@OAI.NumberTheory.Transcendence.Curves.Cover.WindowKit.assembled)
    (@OAI.NumberTheory.Transcendence.Curves.RCost.DetCost.assembled)
    (@OAI.NumberTheory.Transcendence.Arith.Gauge.MinkowskiLaws.assembled.{0, 0})

theorem OAI.NumberTheory.Transcendence.Deep.VerticalPoles.assembled :
    OAI.NumberTheory.Transcendence.Deep.VerticalPoles :=
  @OAI.NumberTheory.Transcendence.Deep.VerticalPoles.assemblyStep
    (@OAI.NumberTheory.Transcendence.Curves.RCost.Standard.assembled)

theorem OAI.NumberTheory.Transcendence.RZ.Rigidity.assembled :
    OAI.NumberTheory.Transcendence.RZ.Rigidity :=
  @OAI.NumberTheory.Transcendence.RZ.Rigidity.assemblyStep
    (@OAI.NumberTheory.Transcendence.TopSite.LocalSlice.assembled.{0, 0})
    (@OAI.NumberTheory.Transcendence.SiteTower.Continuity.assembled.{0, 0, 0, 0, 0})

theorem OAI.NumberTheory.Transcendence.RZ.Constant.assembled :
    OAI.NumberTheory.Transcendence.RZ.Constant :=
  @OAI.NumberTheory.Transcendence.RZ.Constant.assemblyStep
    (@OAI.NumberTheory.Transcendence.RZ.Rigidity.assembled)

theorem OAI.NumberTheory.Transcendence.RZ.Elementary.assembled :
    OAI.NumberTheory.Transcendence.RZ.Elementary :=
  @OAI.NumberTheory.Transcendence.RZ.Elementary.assemblyStep
    (@OAI.NumberTheory.Transcendence.RZ.Constant.assembled)

theorem OAI.NumberTheory.Transcendence.Deep.PX.Jumps.assembled :
    OAI.NumberTheory.Transcendence.Deep.PX.Jumps :=
  @OAI.NumberTheory.Transcendence.Deep.PX.Jumps.assemblyStep
    (@OAI.NumberTheory.Transcendence.RZ.Elementary.assembled)

theorem OAI.NumberTheory.Transcendence.MumfordTate.B.ServiceTheorem.assembled :
    OAI.NumberTheory.Transcendence.MumfordTate.B.ServiceTheorem :=
  @OAI.NumberTheory.Transcendence.MumfordTate.B.ServiceTheorem.assemblyStep

theorem OAI.NumberTheory.Transcendence.MumfordTate.B.LetterTheorem.assembled :
    OAI.NumberTheory.Transcendence.MumfordTate.B.LetterTheorem :=
  @OAI.NumberTheory.Transcendence.MumfordTate.B.LetterTheorem.assemblyStep

theorem OAI.NumberTheory.Transcendence.MumfordTate.L.Trigger.Claim.assembled :
    OAI.NumberTheory.Transcendence.MumfordTate.L.Trigger.Claim :=
  @OAI.NumberTheory.Transcendence.MumfordTate.L.Trigger.Claim.assemblyStep
    (@OAI.NumberTheory.Transcendence.MumfordTate.L.SlotTheorem.assembled)
    (@OAI.NumberTheory.Transcendence.Compiler.Slots.PackingPrinciple.assembled)
    (@OAI.NumberTheory.Transcendence.MumfordTate.L.ComplexityTheorem.assembled)

theorem OAI.NumberTheory.Transcendence.MumfordTate.B.HeightEstimate.assembled :
    OAI.NumberTheory.Transcendence.MumfordTate.B.HeightEstimate :=
  @OAI.NumberTheory.Transcendence.MumfordTate.B.HeightEstimate.assemblyStep
    (@OAI.NumberTheory.Transcendence.MumfordTate.L.MatricesTheorem.assembled)
    (@OAI.NumberTheory.Transcendence.Curves.Cover.SpectralKit.assembled)

theorem OAI.NumberTheory.Transcendence.Arith.Clip.assembled.{«u», «v»} :
    OAI.NumberTheory.Transcendence.Arith.Clip.{«u», «v»} :=
  @OAI.NumberTheory.Transcendence.Arith.Clip.assemblyStep.{«u», «v»}

theorem OAI.NumberTheory.Transcendence.Curves.RCost.Supply.assembled :
    OAI.NumberTheory.Transcendence.Curves.RCost.Supply :=
  @OAI.NumberTheory.Transcendence.Curves.RCost.Supply.assemblyStep
    (@OAI.NumberTheory.Transcendence.Curves.Cover.SpectralKit.assembled)
    (@OAI.NumberTheory.Transcendence.Arith.Clip.assembled.{0, 0})

theorem OAI.NumberTheory.Transcendence.MumfordTate.B.PacketImpossible.assembled :
    OAI.NumberTheory.Transcendence.MumfordTate.B.PacketImpossible :=
  @OAI.NumberTheory.Transcendence.MumfordTate.B.PacketImpossible.assemblyStep
    (@OAI.NumberTheory.Transcendence.MumfordTate.L.Trigger.Claim.assembled)
    (@OAI.NumberTheory.Transcendence.MumfordTate.L.WholeTheorem.assembled)
    (@OAI.NumberTheory.Transcendence.MumfordTate.B.HeightEstimate.assembled)
    (@OAI.NumberTheory.Transcendence.Curves.RCost.Supply.assembled)

theorem OAI.NumberTheory.Transcendence.MumfordTate.B.Dispatch.assembled :
    OAI.NumberTheory.Transcendence.MumfordTate.B.Dispatch :=
  @OAI.NumberTheory.Transcendence.MumfordTate.B.Dispatch.assemblyStep
    (@OAI.NumberTheory.Transcendence.MumfordTate.B.ServiceTheorem.assembled)
    (@OAI.NumberTheory.Transcendence.MumfordTate.B.LetterTheorem.assembled)
    (@OAI.NumberTheory.Transcendence.MumfordTate.B.PacketImpossible.assembled)

theorem OAI.NumberTheory.Transcendence.MumfordTate.B.Preface.assembled :
    OAI.NumberTheory.Transcendence.MumfordTate.B.Preface :=
  @OAI.NumberTheory.Transcendence.MumfordTate.B.Preface.assemblyStep

theorem OAI.NumberTheory.Transcendence.MumfordTate.B.Fixed.assembled :
    OAI.NumberTheory.Transcendence.MumfordTate.B.Fixed :=
  @OAI.NumberTheory.Transcendence.MumfordTate.B.Fixed.assemblyStep
    (@OAI.NumberTheory.Transcendence.Deep.VerticalPoles.assembled)
    (@OAI.NumberTheory.Transcendence.Deep.PX.Jumps.assembled)
    (@OAI.NumberTheory.Transcendence.MumfordTate.B.Dispatch.assembled)
    (@OAI.NumberTheory.Transcendence.MumfordTate.B.Preface.assembled)
