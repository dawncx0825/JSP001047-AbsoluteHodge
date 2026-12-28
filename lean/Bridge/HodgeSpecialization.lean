module
public import Bridge.HodgeTwo
import Bridge.ImaginaryTests
import Bridge.K1Inputs
import OAI.NumberTheory.Transcendence.PeriodBounds.SchwarzBounds.PositiveFormulas
import OAI.NumberTheory.Transcendence.PeriodBounds.GeometricFamilies.VariationProofs
import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.Polarizations.Glow
import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.Heat.HeatHomogeneousFieldsProofs
import OAI.NumberTheory.Transcendence.PeriodBounds.SweepEstimates.ClampedSpeedsProofs

@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.RankTest
open AlgebraicGeometry Matrix Filter Isolate OrbitFrame Disk Disk.LineSource
open OAI.NumberTheory.BirchSwinnertonDyer BSD Common Plate Sing
open OAI.NumberTheory.Transcendence PeriodBounds PeriodBounds.MarkedSystems
open PeriodBounds.GeometricFamilies PeriodBounds.ReturnBounds PeriodBounds.ArithmeticOrbits
open PeriodBounds.SchwarzBounds PP K1 HodgeBounds.FourierGates SurfaceEnergy
open scoped BSD.Common.Analytic
attribute [local instance] binary arena_laws FullBand.Core.holds K1.flag_optics K1.array_recovery
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 170000

/-- Realizing just two systems on one pointed refinement. -/
abbrev CuspSpreading := CommonSpreading @CuspPair

theorem pure_of_two_packets (geo : CuspSpreading) (arith : TwoPacketArithmetic) :
    PureComparison := by
  let := HorizontalClosure.holds
  intro V Y hY d hd p n m b X hl hm hg hx hi int w hw H F hF _
  obtain ⟨K,g,eg,ik,ii⟩ := with_imaginary_unit H
  obtain ⟨D,t,et,pair⟩ := geo V Y hY d hd p n m b X hl hm hg hx hi int
    K (F.comp g) (hF.comp eg) ik
  let f := g.comp t
  have hf := eg.comp et
  obtain ⟨B,hB⟩ := projective_glow.polar_single (Y := asSFT Y) Y.smooth (asSFT_projective Y hY)
    m hm.toDefinesRail
  obtain ⟨coarse,fine⟩ := survey_tests (X := X.pull (F.comp f)) (p := p)
    (int := int.pull (F.comp f)) arith (t.le ii) pair (hB.weight ((F.comp f).lift D.zero)) w
  refine ⟨D,f,hf,coarse,?_⟩
  intro ι _ g l idx _ _ c k γ α tr
  exact descend_fine (X := X) (p := p) (c := c) (F.comp f) (hF.comp hf) hx int w hw fine tr

theorem absolute_of_two_packets (geo : CuspSpreading) (arith : TwoPacketArithmetic) :
    JSP001047 :=
  absolute_of_pure (pure_of_two_packets geo arith)

theorem absolute_of_specialization (geo : CuspSpreading)
    (arith : HodgeBounds.Specialization) : JSP001047 :=
  absolute_of_two_packets geo (two_packet_of_specialization arith)

#print axioms pure_of_two_packets
#print axioms absolute_of_two_packets
#print axioms absolute_of_specialization
#check absolute_of_two_packets
#check absolute_of_specialization
end AbsoluteHodge.Bridge.RankTest
