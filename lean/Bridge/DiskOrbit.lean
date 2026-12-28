module
public import Bridge.ScreenPPOrbit
public import Bridge.DiskBudget
public import Bridge.ScreenPPFocus
public import Bridge.ScreenPPApprox
public import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Beta.Pricing
import OAI.NumberTheory.Transcendence.PeriodBounds.SchwarzBounds.SchwarzProofs
import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.DiskEnergy.InteriorError
import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Mesh.Devices
import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.SurfaceResults
import OAI.NumberTheory.Transcendence.PeriodBounds.LawsProofs
import OAI.NumberTheory.Transcendence.PeriodBounds.FlagInterpolation.OrientationComparisonProofs
import OAI.NumberTheory.Transcendence.PeriodBounds.AmbientSpace.AmbientProofs
import OAI.NumberTheory.Transcendence.PeriodBounds.DigitBand.CropProofs

/-! Produce an interpolating orbit from the normalized camera on the actual grid. -/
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


open SurfaceEnergy
attribute [local instance] Schwarz.holds

set_option maxHeartbeats 700000 in
theorem orbit_camera [DiskErrorBound.{0,1}] [StateCosts] [Vec.Meter] [Vec.Density]
    (s : S.Pitched P σ) (m : Vec.Matches P)
    {ξ : Splits} (gen : Generic S.K S.N S.W ξ)
    {I : Type} [Fintype I] [DecidableEq I] {M : ℕ} {w : I → ℤ}
    {d : Ω → I → ℝ} {H : Ω → Region}
    (hw : InScale M w) (hd : ComparableFrames S.K w d)
    (wid : Wide B S.N M H) (fin : B.Narrow (fun i => Word (H i)))
    {F : Ω → ℂ → Tape ℂ I} {p : I → ℤ} {g : Ω → Gauge I}
    (hp : InScale S.N p) (cam : Camera B.U F p g) :
    Projected S d H p g := by
  have a (i) : Vec.Appraisal (StateSpace.tariff (B.arena i) t (I × Bool)) :=
    Vec.Meter.formulas.canonical _
  have e := bracket_law (seam.trick s m gen I) hw hd wid
  exact projected_of_cost a s hp cam e fin ((camera_budget a s m hp cam).after _ e.units)

theorem disk_motion [DiskErrorBound.{0,1}] [StateCosts] [Vec.Meter] [Vec.Density]
    (s : S.Pitched P σ) (m : Vec.Matches P) {ξ : Splits} (gen : Generic S.K S.N S.W ξ) :
    OrbitDisks S := by
  intro I _ _ M w H F b c D hw wid fin scene hb hc pitch d
  have hd : ComparableFrames S.K w d := ComparableFrames.unrounded S.K w
  obtain ⟨p,g,hp,cam⟩ := focus scene hd pitch hb.1 hc
  exact ⟨p,g,hp,cam,orbit_camera s m gen hw hd wid fin hp cam⟩

end AbsoluteHodge.Bridge.PP
