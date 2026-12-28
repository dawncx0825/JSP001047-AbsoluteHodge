module
public import Bridge.ScreenPPZoom
public import OAI.NumberTheory.Transcendence.PeriodBounds.FlagInterpolation.UniformThresholds
public import OAI.NumberTheory.Transcendence.PeriodBounds.Arena.CalculusProofs
import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Mesh.Devices
import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.SurfaceResults
import OAI.NumberTheory.Transcendence.PeriodBounds.LawsProofs
import OAI.NumberTheory.Transcendence.PeriodBounds.FlagInterpolation.OrientationComparisonProofs
import OAI.NumberTheory.Transcendence.PeriodBounds.AmbientSpace.AmbientProofs
import OAI.NumberTheory.Transcendence.PeriodBounds.DigitBand.CropProofs

/-! A normalized moving frame and its opposite have complementary
readings in the grid. The frame and its inverse are subpower, giving
the full splitting law on the closed unit disk. -/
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

open OAI.NumberTheory.Transcendence.IteratedPeriods
open Matrix
open scoped Matrix.Norms.Frobenius

variable {Ω I : Type} {u : Ultrafilter Ω} [Fintype I] [DecidableEq I]
    {p : I → ℤ} {g : Ω → SchwarzBounds.Gauge I} {F : Ω → ℂ → Tape ℂ I} {z : Ω → ℂ}

lemma steady_shows {f : ℂ → Tape ℂ I} {g : SchwarzBounds.Gauge I}
    {Q C} (h : Steady f p Q g C) {z} (hz : z ∈ Metric.closedBall 0 1) :
    FlagInterpolation.Shows (f z) p (g z).val := by
  have frame := (h.normalized z hz).self_of_nhds.2
  have eq : std (R := ℂ) p = standardFiltration p := by
    ext j v
    exact mem_std
  refine ⟨frame.isUnit,?_⟩
  rw [eq]
  exact frame.push

lemma sample_shows (cam : Camera u F p g) (hz : OnDisk u z) :
    FlagInterpolation.Shows (sample u F z) p (matrixGerm u fun i => (g i (z i)).val) := by
  obtain ⟨C,h⟩ := cam
  apply fuse_shows
  filter_upwards [h,hz] with i hi hzi
  obtain ⟨_,s⟩ := hi
  exact steady_shows s hzi

private lemma all_of_norm {A : Ω → Matrix I I ℂ} {C : ℝ} (k : LogScale u)
    (h : ∀ᶠ i in u, ‖A i‖ ≤ C) :
    k.log.All .sub (matrixGerm u A) := by
  intro i j
  let L := (Matrix.entryLinearMap ℂ ℂ i j).toContinuousLinearMap
  obtain ⟨c,pos,bound⟩ := L.bound
  exact k.log.sub_of_bounded (c * C) (h.mono fun _ hi =>
    (bound _).trans (mul_le_mul_of_nonneg_left hi pos.le))

lemma sample_clear (k : LogScale u) (cam : Camera u F p g) (hz : OnDisk u z) :
    Clear k (matrixGerm u fun i => (g i (z i)).val) := by
  obtain ⟨C,h⟩ := cam
  refine ⟨isUnit_flicker.mpr (.of_forall fun _ => Units.isUnit _), ?_, ?_⟩
  · exact all_of_norm (C := C) k ((h.and hz).mono fun i hi =>
      hi.1.choose_spec.norm (z i) hi.2)
  · rw [← flicker_inv]
    apply all_of_norm (C := C) k
    filter_upwards [h,hz] with i hi hzi
    simpa only [GeneralLinearGroup.coe_inv] using hi.choose_spec.inv (z i) hzi

omit [Fintype I] [DecidableEq I] in
lemma scale_neg {N : ℕ} (r : InScale N p) : InScale N (-p) := by
  intro i
  have := r i
  rw [Pi.neg_apply]
  omega

lemma sample_negative (u : Ultrafilter Ω) (z : Ω → ℂ) (p : I → ℤ) (g : Ω → SchwarzBounds.Gauge I) :
    FlagInterpolation.Shows (sample u (fun i => negative p (g i)) z) (-p)
      (matrixGerm u fun i => (g i (z i)).val) :=
  fuse_shows (.of_forall fun _ => ⟨Units.isUnit _,rfl⟩)

variable [Digit] {B : Batch Ω} [B.VanishingBatch] {t : Therm}
    {S : Station B t} {P : PairGauge} {σ : ℕ → ℝ}

lemma shot_reading (s : S.Pitched P σ)
    (range : InScale S.N p) (cam : Camera B.U F p g) (hz : OnDisk B.U z) :
    (shot S p g z).Shows
      (S.face .plus (sample B.U F z) ⊔ S.face .minus (sample B.U (fun i => negative p (g i)) z)) := by
  have hp := sample_shows cam hz
  have hn := sample_negative B.U z p g
  have c := sample_clear S.K cam hz
  rw [s.toReady.read .plus (hp.fits_iff.mpr range) hp c,
    s.toReady.read .minus (hn.fits_iff.mpr (scale_neg range)) hn c,
    ← (actByGerm (B := B) (t := t) (matrixGerm B.U fun i => (g i (z i)).val)).map_sup,← s.toReady.lineup_join range (scale_neg range),jack_flicker c.unit]
  have b i := (s.good (i := (p i, -p i)) ⟨range i,scale_neg range i⟩).shows
  exact (BandFamily.Shows.cfamily b).wire (.of_forall fun _ => Units.isUnit _)

lemma shot_split (s : S.Pitched P σ) (range : InScale S.N p) (cam : Camera B.U F p g) :
    Split S p g F where
  live z hz := (shot_reading s range cam hz).1
  readings z hz := (shot_reading s range cam hz).2
  inside z hz := by
    rw [(shot_reading s range cam hz).2]
    exact (s.face_colored .plus ((sample_shows cam hz).fits_iff.mpr range)).toInside.sup
      (s.face_colored .minus ((sample_negative B.U z p g).fits_iff.mpr (scale_neg range))).toInside

end AbsoluteHodge.Bridge.PP
