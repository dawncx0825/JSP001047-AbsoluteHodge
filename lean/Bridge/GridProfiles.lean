module
public import Bridge.K1Display
public import Bridge.GridInputs
import OAI.NumberTheory.Transcendence.PeriodBounds.FlagInterpolation.UltraproductFlags
import OAI.NumberTheory.Transcendence.PeriodBounds.FlagInterpolation.BandCompatibility
import OAI.NumberTheory.Transcendence.PeriodBounds.FlagInterpolation.OrientationComparisonProofs
import OAI.NumberTheory.Transcendence.IteratedPeriods.PolarizedFlagFrames
public import OAI.NumberTheory.Transcendence.PeriodBounds.Arena.CalculusProofs

/-! Use the frame selected by the assignment, freeze its degrees, and use
the grid on those degrees. Compare ProfileCalibration and PeriodAssignment. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.PP
open OAI.NumberTheory.Transcendence PeriodBounds HodgeBounds Filter
open Schanuel.MovingFlags LimitStates Arena Matrix

attribute [local instance] FullBandLaws.holds Arena.Facts.holds

variable [Digit] {α : Type} {B : Batch α} [B.VanishingBatch] {t : Therm}
    {T : Type} [TopologicalSpace T] {P : MarkedLines T}
    {I : Type} [Fintype I] [DecidableEq I] {b : MarkedBlock P I}
    {W : Square B t} {N : ℕ} {E : ArchChart b}

omit [Digit] in
theorem frame_range (h : E.Plays N) (x : P.Y) {q g}
    (a : IteratedPeriods.PolarizedFlagFrame (E.B x) (E.F x) q g) (j : I) :
    Grid.In N (q j,0-q j) := by
  have f := h.fits x
  have step : E.F x (q j) ≠ E.F x (q j+1) := by
    intro he
    have ht := a.mem.mpr (IteratedPeriods.PolarizedFlagFrame.single_mem_standardFiltration j le_rfl)
    rw [he] at ht
    simpa using (a.mem.mp ht) j (by omega)
  have lo : -(N:ℤ) ≤ q j := by
    by_contra! bad
    exact step (le_antisymm (le_top.trans ((ge_of_eq f.lo).trans (f.anti (by omega))))
      (f.anti (by omega)))
  have hi : q j ≤ N := by
    by_contra! bad
    exact step (le_antisymm ((f.anti (by omega)).trans ((le_of_eq f.hi).trans bot_le))
      (f.anti (by omega)))
  exact ⟨⟨lo,hi⟩,by constructor <;> omega⟩

omit [B.VanishingBatch] in
theorem cp_choice (h : E.Plays N) (j : α) (x : P.Y) :
    ∃ q g, IteratedPeriods.PolarizedFlagFrame (E.B x) (E.F x) q g ∧
      E.cp W j x = (StateSpace.cfamily (Vec.line W j 0 ∘ q)).wire g := by
  obtain ⟨r,S,hf⟩ := IteratedPeriods.PolarizedFlagFrame.of_positive (h.antipodal x).1
  let : Nonempty (ComplexState (B.arena j) t I) :=
    ⟨StateSpace.cfamily fun _ => Vec.line W j 0 0⟩
  exact Classical.epsilon_spec (p := fun y => ∃ q g,
    IteratedPeriods.PolarizedFlagFrame (E.B x) (E.F x) q g ∧
    y = (StateSpace.cfamily (Vec.line W j 0 ∘ q)).wire g) ⟨_,r,S,hf,rfl⟩

theorem cp_good [∀ j, (B.arena j).Spry] {k : LogScale B.U} {A : PairGauge}
    {speed : ℕ → ℝ} (h : E.Plays N) (grid : Grid.Core A k N speed W)
    (x : α → P.Y) : BandFamily.Good (fun j => E.cp W j (x j)) := by
  choose q g hf he using fun j => cp_choice (W := W) h j (x j)
  have bounds : ∀ᶠ j in B.U, FlagInterpolation.InScale N (q j) :=
    Eventually.of_forall fun j i => (frame_range h _ (hf j) i).1
  obtain ⟨r,_,hr⟩ := FlagInterpolation.freeze_degree bounds
  have good (i : I) : (W.raw (r i,0-r i)).Good := by
    obtain ⟨j,hj⟩ := hr.exists
    exact grid.good (hj ▸ frame_range h _ (hf j) i)
  have units := Eventually.of_forall (f := (B.U : Filter α)) fun j => (hf j).isUnit
  let fam := BandFamily.cfamily fun i => W.raw (r i,0-r i)
  have eq : ∀ᶠ j in B.U, fam.wire g j = E.cp W j (x j) := by
    filter_upwards [hr] with j hj
    rw [he,hj]
    rfl
  have hs := ((BandFamily.Shows.cfamily fun i => (good i).shows).wire units).of_eventuallyEq eq
  refine ⟨hs.live.localized, ?_⟩
  filter_upwards [((BandFamily.Good.cfamily good).wire units).maxwell,eq]
  exact fun _ mw e => e ▸ mw

end AbsoluteHodge.Bridge.PP

