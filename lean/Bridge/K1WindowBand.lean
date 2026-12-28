module
public import Bridge.K1PositiveVenue
public import Bridge.K1Profile
import Bridge.K1Inputs
import OAI.NumberTheory.Transcendence.PeriodBounds.ThetaGates.PuncturedDomainsProofs
import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MetricMesh.ReferenceChartsProofs
import OAI.NumberTheory.Transcendence.PeriodBounds.Crossing.CyclicCrossingProofs
import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.QuotientMetricResults
import OAI.NumberTheory.Transcendence.PeriodBounds.MetricCompletion.SpacePurity

@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.K1
open OAI.NumberTheory.Transcendence PeriodBounds HodgeBounds FourierGates Filter
open Schanuel ShiftedLattice MovingFlags VolumeComparison PriceSelection
open SchwarzBounds LimitStates MarkedSystems PP DiagramBounds SurfaceMetric Arena
open scoped Alphabet
attribute [local instance] FieldComparison.CentroidCosts.holds JointSelection.of_prerequisites
  Arena.Facts.holds StateSpace.CoreLaw.holds FullBand.Core.holds ResidueTerms.Claims.holds stock Plank.holds
  OriginalSpaceLaws.holds flag_optics array_recovery Keel.holds CyclicCoordinates.Claims.holds
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 220000
variable [Digit] {V : Chapel} {Z : Type} {a : ℕ → Hour V Z}
    {u U : Ultrafilter ℕ} {k : LogScale u} {E : ArchCharts V} {α : ℝ}
    {big : ∀ i, 2 ≤ k.height i}

def WindowBand (E : ArchCharts V) (A : Arena) (f : Motifs V A) (k D ε h J : ℝ) : Prop :=
  ∀ (j : V.J) (K : Region), ∃ d : A (Keys (V.f j).I K),
    (E j).CalibrationBudget k Therm.front (f j K) d D ε ∧
    ∀ G : Glow A, dist (debut G Therm.front J ((duetRack (V.f j).I K).echo (fun _ => d)))
      ((duetRack (V.f j).I K).bill G Therm.front J) ≤ h * √(Real.log k)

def Priced (k : LogScale u) (E : ArchCharts V) (D : ℝ) (x : EvaluationWindow a) : Prop :=
  ∀ ε > 0, ∀ h > 0, ∀ J, 0 ≤ J →
    ∀ᶠ i in u, WindowBand E (x.arch i) (x.motifs i) (k.height i) D ε h J

theorem priced_window (chosen : Digit.val = 2 ∨ Digit.val = 5)
    {m : Choices a U} {x : EvaluationWindow a}
    (h : seesEar (k := k) big Therm.front E m x) :
    ∀ᶠ D in atTop, Priced k E D x := by
  obtain ⟨s,W,⟨_,N,_,g,hp⟩,rfl⟩ := h
  let T := thermal_survey chosen big s
  have van : T.B.VanishingBatch := inferInstance
  have spry (i) : (T.B.arena i).Spry := inferInstanceAs (T.fuel i).A.Spry
  have ok (j : V.J) := budgets (B:=T.B) (trace_asScale k big) g
    (V.f j).punctured.smallArea (hp j)
  filter_upwards [eventually_all.mpr fun j => (ok j).often] with D bands ε ep h hh J hj
  have cond (j : V.J) := playing_distance (I:=fun _ : Unit => (V.f j).I)
    (fun _ => (ok j).played) (chop_bytes _) J h hh
  filter_upwards [eventually_all.mpr fun j => bands j ε ep,eventually_all.mpr cond]
    with i pay near j K
  exact ⟨_,pay j K,fun G => near j K (duetRack (V.f j).I K) J hj le_rfl G⟩

#print axioms priced_window
end AbsoluteHodge.Bridge.K1
