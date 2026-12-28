module
public import Bridge.HodgeSurveyGrid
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

/-- One fixed window for the effective twist. The untwisted calculation
can use different sequences of precisions, charts and exponents. -/
def TwoPacketArithmetic : Prop :=
  ∀ {D : Hall} (s : LineSource D),
    (∃ᶠ N in atTop, SurveyAt (fun _ : Unit => s) Bool N (3/4)) ∧
    ∃ᶠ N in atTop, ∀ {α lo hi : ℝ}, SchwarzBounds.Window α lo hi →
      SurveyAt (fun _ : Unit => s) labels N α

theorem two_packet_of_specialization (h : HodgeBounds.Specialization) :
    TwoPacketArithmetic := by
  intro D s
  constructor
  · apply Eventually.frequently
    apply Eventually.of_forall
    intro N
    exact survey_of_specialization (fun _ : Unit => s) h Bool N (3/4)
  · apply Eventually.frequently
    apply Eventually.of_forall
    intro N α lo hi win
    exact survey_of_specialization (fun _ : Unit => s) h labels N α

def CuspPair (X : Panel 2 W I) (p : ℕ) : Prop :=
  (raised (rowPanel X p) p).toHodgeSystem.Seeded ∧ (rowPanel X p).toHodgeSystem.Seeded

theorem survey_tests (a : TwoPacketArithmetic) (ii : Complex.I ∈ W.E) (h : CuspPair X p)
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
    refine ⟨fun _ => 2*(p:ℤ),((a s).1.and_eventually
      ((hp s).and ((eventually_ge_atTop 1).and cr))).mono ?_⟩
    rintro N ⟨sv,plays,hn,c⟩
    exact ⟨_,_,_,win,PP.floor,survey_coarse (fun _ : Unit => s) _ ii win plays hn c sv⟩
  · obtain ⟨s,T,U,v,t,av,hY⟩ := adapted_source h.2
    have y := rowPanel_integral (X := X) int p
    have ay := (single_row (X := X) (s := W.zero) (p := p) wt).adapted
    have cr := center_ready (fun _ : Unit => s) () t av y ay hY
    have pass := passes t av y ay hY
    refine ((a s).2.and_eventually
      ((hp s).and ((eventually_ge_atTop 1).and (cr.and pass)))).mono ?_
    rintro N ⟨sv,plays,hn,c,pr⟩
    exact survey_pair (fun _ : Unit => s) _ ii w plays hn c
      (diagonal_of_transfer t av y pr) sv

#print axioms two_packet_of_specialization
#print axioms survey_tests
end AbsoluteHodge.Bridge.RankTest
