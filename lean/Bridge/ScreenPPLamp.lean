module
public import Bridge.ScreenPPExact
public import Bridge.ScreenPPHeat
public import OAI.NumberTheory.Transcendence.PeriodBounds.FlagInterpolation.UniformThresholds
public import OAI.NumberTheory.Transcendence.PeriodBounds.Arena.CalculusProofs
import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Mesh.Devices
import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.SurfaceResults
import OAI.NumberTheory.Transcendence.PeriodBounds.LawsProofs
import OAI.NumberTheory.Transcendence.PeriodBounds.FlagInterpolation.OrientationComparisonProofs
import OAI.NumberTheory.Transcendence.PeriodBounds.AmbientSpace.AmbientProofs
import OAI.NumberTheory.Transcendence.PeriodBounds.DigitBand.CropProofs

/-! Construct the complete simultaneous assignment on a pitched grid.
A marked grid with an activated seed then gives a device whose active
fee is bounded uniformly away from zero for each fixed upper exponent. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.PP
open OAI.NumberTheory.Transcendence.PeriodBounds
open OAI.NumberTheory.Transcendence.Schanuel.MovingFlags
open StateSpace Filter LimitStates FlagInterpolation FullBand

attribute [local instance] Arena.Facts.holds FullBand.Numeric.holds StateLaws.holds StepMotion.holds
  Stove.holds Lens.holds Nesting.holds BandStepComparison.holds DigitBand.CropLaw.holds
  AmbientSpace.AmbientLaw.holds AmbientSpace.StepLaw.holds
  ThermalInput.of_prerequisites Direct.of_prerequisites

theorem local_assignment_bounds : LocalAssignmentBounds where
  toFacts := inferInstance
  lanterns S _ _ p step := by
    refine ⟨p.toReady.countable,?_,?_,?_⟩
    · intro ξ q
      have a := p.mobile q
      have f := p.fuses q
      have m := aimed_of_mobile a
      have c : S.GaugeStepEstimate _ _ := ⟨p,step⟩
      have r := (c.across q).ranged c
      exact ⟨p.images q, a, f, r, m, strict_of_mobile p.trace a m r f,
        p.toReady.eta_nonneg _,p.toReady.eta_anti ξ.le,p.toReady.eta_le _,
        p.toReady.hot_read _,p.toReady.hot_read _⟩
    · intro I _ X ξ ζ hx hξ hζ eq le
      classical
      let := Fintype.ofFinite I
      exact p.toReady.tail hξ hx hζ eq le
    · intro I _ X ξ ζ hx hξ hζ eq le
      classical
      let := Fintype.ofFinite I
      exact p.toReady.head hξ hx hζ eq le

open CuspComparison HodgeBounds SchwarzBounds

theorem assigned_built [Digit] {Ω : Type} {B : Batch Ω} [B.VanishingBatch] {t : Therm}
    {k : LogScale B.U} {a : Activation B} {W : Square B t} {P : PairGauge}
    {N : ℕ} {σ : ℕ → ℝ} (ha : a.ActivatedSeed k) (mark : a.Mark W)
    (built : Grid.Built P k N σ W) :
    SimultaneousAssignments k N W (nonnegativeSpeed σ) (Station.assignedFlags ⟨k,N,W⟩) := by
  let S : Station B t := ⟨k,N,W⟩
  have p : S.Pitched P σ := ⟨⟨built.toCore,ha.1⟩,built⟩
  have z : (W.node (0,0)).StepAt 0 := mark.marker_eq.symm ▸ B.step_mc t
  exact local_assignment_bounds.lanterns S p z

def Device.of_built [Digit] [FullBand.Core] {V : Chapel} {Z : Type} {z : Z}
    {S : Scale ℕ} {k : LogScale S.U} {N : ℕ} {hi : ℝ} {d : ℕ → Hour V Z}
    (arch : ℕ → Arena) (pick : ∀ i, (d i).Choice z)
    (marks : ∀ i, Motifs V (arch i)) (W : Square ⟨S,arch⟩ Therm.front)
    [Batch.VanishingBatch ⟨S,arch⟩]
    {P : PairGauge} {σ : ℕ → ℝ} (built : Grid.Built P k N σ W)
    {a : Activation ⟨S,arch⟩} (ha : a.ActivatedSeed k) (mark : a.Mark W) :
    Device d k N hi z :=
  Device.of_activation arch pick marks W _ _ (assigned_built ha mark built) ha mark

end AbsoluteHodge.Bridge.PP
