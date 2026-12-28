module
public import Bridge.K1ChosenSurvey
public import Bridge.HodgeSpecialization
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

variable {W : Hall} {I : Type} [Fintype I] [DecidableEq I] {X : Panel 2 W I}
    {p : ℕ} {int : X.toArithmeticSystem.Integral}
local notation "u₀" => Ultrafilter.of (atTop : Filter ℕ)
local notation "labels" => Option (Fin 1)

/-- Arithmetic comparison for the two required screens, with a common
speed for all measurements within each test. -/
theorem chosen_tests (ii : Complex.I ∈ W.E) (h : CuspPair X p)
    (wt : SingleWeight (X.fiber W.zero) (2*(p:ℤ))) (w : I → ℤ) :
    Coarse (X := X) int p ∧
    ∃ᶠ N in atTop, PairAt (PanelScreen.screen (rowPanel_integral int p) 0) N w := by
  let := SurfaceEnergy.DiskErrorBound.holds.{0,1}
  let := StateCosts.holds
  let := Vec.Meter.holds
  let := Vec.Density.holds
  have hp (s : LineSource W) : ∀ᶠ N : ℕ in atTop,
      ∀ j, ((charts (fun _ : Unit => s)) j).Plays N :=
    eventually_all.mpr (fun _ => s.plays)
  constructor
  · obtain ⟨s,T,U,v,t,av,hY⟩ := adapted_source h.1
    have cr := center_ready (fun _ : Unit => s) () t av
      (raised_integral (rowPanel_integral int p) p) (single_raised (X := X) (s := W.zero) (p := p) wt) hY
    have win : SchwarzBounds.Window (3/4) (9/10) (19/20) := by constructor <;> norm_num
    refine ⟨fun _ => 2*(p:ℤ),((hp s).and ((eventually_ge_atTop 1).and cr)).frequently.mono ?_⟩
    rintro N ⟨plays,hn,c⟩
    exact ⟨_,_,_,win,PP.floor,chosen_coarse (fun _ : Unit => s) _ ii win plays hn c⟩
  · obtain ⟨s,T,U,v,t,av,hY⟩ := adapted_source h.2
    have y := rowPanel_integral (X := X) int p
    have ay := (single_row (X := X) (s := W.zero) (p := p) wt).adapted
    have cr := center_ready (fun _ : Unit => s) () t av y ay hY
    have pass := passes t av y ay hY
    refine ((hp s).and ((eventually_ge_atTop 1).and (cr.and pass))).frequently.mono ?_
    rintro N ⟨plays,hn,c,pr⟩
    exact chosen_pair ii w plays hn c t av pr

theorem pure_of_cusp (geo : CuspSpreading) :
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
  obtain ⟨coarse,fine⟩ := chosen_tests (X := X.pull (F.comp f)) (p := p)
    (int := int.pull (F.comp f)) (t.le ii) pair (hB.weight ((F.comp f).lift D.zero)) w
  refine ⟨D,f,hf,coarse,?_⟩
  intro ι _ g l idx _ _ c k γ α tr
  exact descend_fine (X := X) (p := p) (c := c) (F.comp f) (hF.comp hf) hx int w hw fine tr

theorem absolute_of_cusp (geo : CuspSpreading) :
    JSP001047 :=
  absolute_of_pure (pure_of_cusp geo)

#print axioms chosen_tests
#print axioms pure_of_cusp
#print axioms absolute_of_cusp
#check absolute_of_cusp
end AbsoluteHodge.Bridge.RankTest
