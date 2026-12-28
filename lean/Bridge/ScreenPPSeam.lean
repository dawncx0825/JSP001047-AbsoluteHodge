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

/-! Split the assigned flag into active and dormant contributions in
moving coordinates. Both sides are retained on the original wide band. -/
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

set_option maxHeartbeats 600000 in
theorem seam : Seam where
  toFacts := inferInstance
  trick := by
    intro _ Ω B _ _ t S P σ h m ξ gen I _ _
    have split := h.toReady.prism_s (I := I) gen
    refine ⟨split.red,split.blue,split.shard,h.toReady.conj_bulb _,h.toReady.conj_veil _,
      ?_,?_,?_⟩
    · intro F G hf hg length
      have x := (h.face_colored .plus hf).active (calm_s gen)
      have y := (h.face_colored .plus hg).active (calm_s gen)
      rw [length] at x
      exact sub_left_inj.mp (x.trans y.symm)
    · intro F G hf hg w d hd
      have hv : (Pack.two w F G).Valid S.N := by
        intro i; fin_cases i; exact hf; exact hg; exact hg
      rw [h.toReady.round_wire (X := Pack.two w F G) hd hv]
      have moved_eq : moved d (Pack.two w F G) = ![move d F,move d G,move d G] := by
        funext i
        fin_cases i <;> rfl
      rw [moved_eq,flame,h.toReady.flash_two (f := move d F) (g := move d G) gen (hf.push (matUnit hd.unit))
        (hg.push (matUnit hd.unit)), FullBand.conj_sup]
      unfold returnToLattice doubleUp hold front
      exact congrArg (FullBand.wire (fun i => scaleD (d i))) (sup_sup_sup_comm ..)
    · intro M w hw d hd H wid
      exact h.retains hd hw wid

end AbsoluteHodge.Bridge.PP
