module
public import Bridge.HodgeSurvey
import OAI.NumberTheory.Transcendence.PeriodBounds.SchwarzBounds.PositiveFormulas
import Bridge.K1Inputs

@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.RankTest
open Filter Disk Disk.LineSource OrbitFrame Isolate OAI.NumberTheory.Transcendence.PeriodBounds.ArithmeticOrbits
open OAI.NumberTheory.Transcendence PeriodBounds PeriodBounds.MarkedSystems
open PeriodBounds.HodgeBounds FourierGates PeriodBounds.SchwarzBounds PP K1
open Schanuel.MovingFlags DigitWindows LimitStates FlagInterpolation SurfaceEnergy Device Topology

attribute [local instance] binary FieldComparison.CentroidCosts.holds Arena.Facts.holds
  StateSpace.CoreLaw.holds FullBand.Core.holds ResidueTerms.Claims.holds stock OriginalSpaceLaws.holds
  K1.flag_optics K1.array_recovery
variable {W : Hall} {J I : Type} [Fintype J] [DecidableEq J] [Fintype I] [DecidableEq I]
    (L : J → LineSource W) (X : Screen W (Option I))

local notation "labels" => Option (Fin 1)
local notation "u₀" => Ultrafilter.of (atTop : Filter ℕ)

set_option maxHeartbeats 1800000 in
theorem survey_coarse (ii : Complex.I ∈ W.E)
    {N : ℕ} {α lo hi : ℝ} (win : Window α lo hi)
    (plays : ∀ j, ((charts L) j).Plays N) (hn : 1 ≤ N)
    (center : CenterReady L X N) (t : SurveyAt L Bool N α) :
    DoubleComparisonAt PP.floor (fun _ : Unit => X) N Bool α lo hi := by
  intro τ _ v hv
  obtain ⟨U,hU,r,run⟩ := t v hv
  refine ⟨U,hU,r,1,le_rfl,fun _ => u₀,fun _ => Ultrafilter.of_le _,?_⟩
  intro S k b sch _ T _ q s _ query
  have env := environment (blocks L) (family L) ii hv win (Ultrafilter.of_le _) sch hU
    (fun j => (L j).shown U) (Eventually.of_forall fun i => sounds L (b i)) (charts L) hn plays
  obtain ⟨G,R,gr,_,bound⟩ := uniform_grids (d := packetHours (blocks L) (family L) b)
    (.inl rfl) sch.scale.tr env.big env.size (Ultrafilter.of_le (atTop : Filter ℕ)) (charts L) hi lo
  obtain ⟨C,pos,atc⟩ := center Bool win v sch env G gr ⟨R,bound⟩
  let D := ChartGrid.devices (charts L) G hi
  exact Device.compare_output D (fun _ p => X.score S b p) sch.scale.tr win pos
    (framed_of_ears sch.scale.tr gr hn plays (run sch env)) (atc.compute sch.scale.tr)
    q (fun d => (DoubleTestCriterion.of_prerequisites (query d)).1)

set_option maxHeartbeats 1800000 in
theorem survey_pair (ii : Complex.I ∈ W.E) (w : I → ℤ)
    {N : ℕ} (plays : ∀ j, ((charts L) j).Plays N) (hn : 1 ≤ N)
    (center : CenterReady L X N) (dg : DiagonalGrid L X N)
    (t : ∀ {α lo hi : ℝ}, Window α lo hi → SurveyAt L labels N α) :
    PairAt X N w := by
  intro α lo hi win τ _ v hv
  obtain ⟨U,hU,r,run⟩ := t win v hv
  refine ⟨u₀,Ultrafilter.of_le _,U,hU,r,?_⟩
  intro S k b sch
  have env := environment (blocks L) (family L) ii hv win (Ultrafilter.of_le _) sch hU
    (fun j => (L j).shown U) (Eventually.of_forall fun i => sounds L (b i)) (charts L) hn plays
  obtain ⟨G,gr,bound,prof⟩ := dg win v hv sch env
  obtain ⟨C,pos,atc⟩ := center labels win v sch env G gr bound
  let D := ChartGrid.devices (charts L) G hi
  intro s _ d _ box
  obtain ⟨A,st,eq⟩ := select_label D (fun _ p => X.score S b p) sch.scale.tr win pos
    (framed_of_ears sch.scale.tr gr hn plays (run sch env)) (atc.compute sch.scale.tr) prof
    (scalarTest S (middle s) w) (scalarTest_ok box w)
  exact ⟨A,st,fun i => eq i none⟩

#print axioms survey_coarse
#print axioms survey_pair
end AbsoluteHodge.Bridge.RankTest
