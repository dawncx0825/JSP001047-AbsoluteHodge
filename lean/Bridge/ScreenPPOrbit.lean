module
public import Bridge.ScreenPPReplay
public import Bridge.GridDevice
import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Mesh.Devices
import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.SurfaceResults
import OAI.NumberTheory.Transcendence.PeriodBounds.LawsProofs
import OAI.NumberTheory.Transcendence.PeriodBounds.FlagInterpolation.OrientationComparisonProofs
import OAI.NumberTheory.Transcendence.PeriodBounds.AmbientSpace.AmbientProofs
import OAI.NumberTheory.Transcendence.PeriodBounds.DigitBand.CropProofs

/-! Interpolation of a single orbit suffices for every slot of an activated grid. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.PP
open OAI.NumberTheory.Transcendence.PeriodBounds
open OAI.NumberTheory.Transcendence.Schanuel.MovingFlags
open StateSpace Filter LimitStates FlagInterpolation FullBand

attribute [local instance] Arena.Facts.holds FullBand.Numeric.holds StateLaws.holds StepMotion.holds
  Stove.holds Lens.holds Nesting.holds BandStepComparison.holds DigitBand.CropLaw.holds
  AmbientSpace.AmbientLaw.holds AmbientSpace.StepLaw.holds
  ThermalInput.of_prerequisites Direct.of_prerequisites
open FlagInterpolation.TransverseCharts FlagInterpolation.Station
open Matrix
open scoped Alphabet

open HodgeBounds SchwarzBounds

variable [Digit] {Ω : Type} {B : Batch Ω} [B.VanishingBatch] [∀ i, (B.arena i).Spry]
    {t : Therm} {S : Station B t} {P : PairGauge} {σ : ℕ → ℝ}

/-- Only the canonical moving frame and one choice of normalized gauge are needed. -/
def OrbitDisks (S : Station B t) : Prop :=
  ∀ {I : Type} [Fintype I] [DecidableEq I] {M : ℕ} {w : I → ℤ} {H : Ω → Region}
    {F : Ω → ℂ → Tape ℂ I} {b c : ℝ} {D : LogScale B.U},
    InScale M w → Wide B S.N M H → B.Narrow (fun i => Word (H i)) →
    Scene B.U S.N F → b ∈ Set.Ioo (0:ℝ) 1 → 0 < c → Pitch S.K b D →
    let d := fun i j => factor (S.K.height i) (w j)
    ∃ p g, InScale S.N p ∧ Camera B.U (zoomFlag d (zoom D c) F) p g ∧
      Projected S d H p g

theorem slides_of_orbit (s : S.Pitched P σ) (m : Vec.Matches P)
    {ξ : Splits} (gen : Generic S.K S.N S.W ξ) (o : OrbitDisks S) :
    (S.assignedFlags ξ).Slides S.K S.N := by
  intro I _ _ M w H F G b c D hw wid fin scene fits hb hc pitch
  have hd := ComparableFrames.unrounded S.K w
  obtain ⟨p,g,range,cam,pr⟩ := o hw wid fin scene hb (half_pos hc) pitch
  have q := seam.trick s m gen I
  have read := replay s q (bracket_law q hw hd wid) hd range cam pr fits
  exact pull_zoom hc hd read.all.fills

namespace ChartGrid

variable {V : Chapel} {Z : Type} {z : Z} {A : Scale ℕ} {k : LogScale A.U} {N : ℕ}
    {hi : ℝ} {d : ℕ → Hour V Z} (G : ChartGrid d k N z) (E : ArchCharts V)

def station : Station ⟨A,G.arch⟩ Therm.front := ⟨k,N,G.W⟩

theorem pitched : G.station.Pitched G.gauge G.speed :=
  ⟨⟨G.grid.toCore,G.seed.1⟩,G.grid⟩

theorem slides [FullBand.Core] (m : Vec.Matches G.gauge) (o : OrbitDisks G.station)
    {b : ℝ} (h : b ∈ Set.Ioo 0 1) (safe : b ∉ (G.device E hi).bad) :
    ((G.device E hi).tint h safe).L.Slides k N := by
  let ξ : Splits := ⟨b,b,h.1,le_rfl,h.2⟩
  intro I _ _ M w H F X a c D hw wid fin scene fits ha hc pitch
  exact slides_of_orbit G.pitched m (ξ := ξ) ⟨safe,safe⟩ o hw wid fin scene fits ha hc pitch

end ChartGrid
end AbsoluteHodge.Bridge.PP
