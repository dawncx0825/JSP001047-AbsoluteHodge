module
public import Bridge.ScreenPPNormalize
public import Bridge.GridDevice
import OAI.NumberTheory.Transcendence.PeriodBounds.OrbitSpeed.HodgeFlag
import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.IntegerWire
import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.PeriodAssignment
import OAI.NumberTheory.Transcendence.PeriodBounds.LawsProofs
import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Beta.Adapters
import OAI.NumberTheory.Transcendence.PeriodBounds.FlagInterpolation.OrientationComparisonProofs
import OAI.NumberTheory.Transcendence.PeriodBounds.FlagInterpolation.BandCompatibility

/-! Grid coordinates respect all changes of the Betti marking for every sufficiently late sample. Use only the assignment component of the variation estimates. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.PP
open OAI.NumberTheory.Transcendence PeriodBounds HodgeBounds Filter
open Schanuel.MovingFlags LimitStates Arena Matrix FlagInterpolation SchwarzBounds
open IteratedPeriods Schanuel.Circuit

attribute [local instance] FullBandLaws.holds Arena.Facts.holds StateLaws.holds

variable [Digit] [FullBand.Core] {S : Scale ℕ} {k : LogScale S.U} {N : ℕ}
    {V : Chapel} {Z : Type} {a : ℕ → Hour V Z} {z : Z} {hi : ℝ} {E : ArchCharts V}

lemma grid_turn (G : ChartGrid a k N z) (j : V.J) (h : (E j).Plays N) :
    ∀ᶠ i in S.U, ∀ R : Region, Equivariant ((G.device E hi).marks i) j R := by
  have hv := G.van
  have charges : ∀ᶠ i in S.U, ArchChart.SectorCharges N G.W i :=
    ArchChart.coins (grid_inputs G.grid.toCore).1
  filter_upwards [charges] with i ci R x y p
  have hf := hv.flare i
  have ho := hv.fold i
  have hc : (E j).cp G.W i y =
      ((E j).cp G.W i x).wire ((V.f j).brass.turn x y p) := by
    rw [ArchChart.cp,ArchChart.cp,h.change x y p]
    apply Vec.assignment.reframe (h.pos x) (h.coin ci x)
      _ ((V.f j).brass.turn_unit ..) (h.pair_change ..)
    rw [← h.change]
    exact h.pos _
  change ((E j).cp G.W i y).restrict (R.all _) = _
  rw [hc]
  unfold UnmarkedBlock.turn
  rw [DigitWindows.ccontra_map _ (fun r x => by simp)]
  exact StateSpace.restrict_wire_int _ ((V.f j).brass.change x y p) R

end AbsoluteHodge.Bridge.PP
