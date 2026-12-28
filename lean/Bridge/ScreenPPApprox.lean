module
public import Bridge.ScreenPPSignal
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.DiskEnergy.InterpolationError
import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Mesh.Devices
import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.SurfaceResults
import OAI.NumberTheory.Transcendence.PeriodBounds.LawsProofs
import OAI.NumberTheory.Transcendence.PeriodBounds.FlagInterpolation.OrientationComparisonProofs
import OAI.NumberTheory.Transcendence.PeriodBounds.AmbientSpace.AmbientProofs
import OAI.NumberTheory.Transcendence.PeriodBounds.DigitBand.CropProofs

/-! Use the disk energy estimate on the entire space of states before passing to finite bands. A camera with small normalized cost gives the required interpolating disk. -/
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

open OAI.NumberTheory.Transcendence.Schanuel.CAT Metric
open scoped Topology
open SurfaceEnergy
variable [Digit] {Ω I : Type} [Fintype I] [DecidableEq I]
    {B : Batch Ω} [B.VanishingBatch] [∀ i, (B.arena i).Spry]
    {t : Therm} {S : Station B t} {f : ∀ i, ℂ → ComplexState (B.arena i) t I}

omit [DecidableEq I] [B.VanishingBatch] [∀ i, (B.arena i).Spry] in
theorem disk_approx [DiskErrorBound.{0,1}] [∀ i, PureSpace (ComplexState (B.arena i) t I)]
    {T : ∀ i, Form (ComplexState (B.arena i) t I)}
    (appr : ∀ i, Vec.Appraisal (T i)) (tr : B.Trace S.K) (tw : 0 < t.width)
    (budget : InBudget S f) :
    ∃ g : ∀ i, ℂ → ComplexState (B.arena i) t I,
      (∀ᶠ i in B.U, ContinuousOn (f i) (closedBall 0 1) ∧
        WHolo (g i) (closedBall 0 1) ∧ ∀ z, ‖z‖ = 1 → g i z = f i z) ∧
      ∀ z : Ω → ℂ, (∀ᶠ i in B.U, ‖z i‖ ≤ 1/2) →
        Tendsto (fun i => dist (g i (z i)) (f i (z i)) / unitScale S i) B.U (𝓝 0) := by
  classical
  have pos i : 0 < unitScale S i := mul_pos (Real.sqrt_pos.mpr (tr.log_pos _)) tw
  obtain ⟨C,lip⟩ := budget.lip
  have cont : ∀ᶠ i in B.U, ContinuousOn (f i) (closedBall 0 1) := by
    filter_upwards [lip] with i h
    let L : NNReal := ⟨Real.exp (C * S.K.height i) * unitScale S i,
      (mul_pos (Real.exp_pos _) (pos i)).le⟩
    have hl : LipschitzOnWith L (f i) (closedBall 0 1) := by
      apply LipschitzOnWith.of_dist_le_mul
      intro z hz w hw
      exact ((div_le_iff₀ (pos i)).mp (h z hz w hw)).trans_eq (mul_right_comm _ _ _)
    exact hl.continuousOn
  let u (i : Ω) : C(Circle, ComplexState (B.arena i) t I) :=
    if h : ContinuousOn (f i) (closedBall 0 1) then
      ⟨fun z => f i z,h.comp_continuous continuous_subtype_val
        (fun z => sphere_subset_closedBall z.property)⟩
    else ContinuousMap.const _ (f i 0)
  have data : ∀ᶠ i in B.U,
      DiskData (T i) (unitScale S i) (f i) (u i) (Real.exp (C * S.K.height i)) := by
    filter_upwards [cont,lip] with i hc hl
    exact ⟨(appr i).valid,pos i,fun hz hw => hl _ hz _ hw,fun z => by simp [u,hc]⟩
  refine ⟨fun i => OAI.NumberTheory.Transcendence.Schanuel.CAT.fill (u i),?_,?_⟩
  · filter_upwards [cont,data] with i hc hd
    refine ⟨hc,wholo_fill _,fun z hz => ?_⟩
    let w : Circle := ⟨z,mem_sphere_zero_iff_norm.mpr hz⟩
    exact (fill_circle _ w).trans (hd.rim w).symm
  · intro z hz
    refine Metric.tendsto_nhds.mpr fun ε he => ?_
    have hi : closedBall (0:ℂ) (1/2) ⊆ ball 0 1 := closedBall_subset_ball (by norm_num)
    have step := DiskErrorBound.approx S.K.grows data (budget.cost T appr)
      (isCompact_closedBall _ _) hi (half_pos he)
    filter_upwards [hz,step] with i hzi est
    rw [Real.dist_eq,sub_zero,abs_of_nonneg (div_nonneg dist_nonneg (pos i).le),dist_comm]
    exact (est _ (mem_closedBall_zero_iff.mpr hzi)).trans_lt (half_lt_self he)

variable {P : PairGauge} {σ : ℕ → ℝ} {d : Ω → I → ℝ} {H : Ω → Region}
    {p : I → ℤ} {g : Ω → SchwarzBounds.Gauge I} {F : Ω → ℂ → Tape ℂ I}

omit [∀ i, (B.arena i).Spry] in
lemma shot_length (s : S.Pitched P σ) (range : InScale S.N p) (cam : Camera B.U F p g)
    {z : Ω → ℂ} (hz : OnDisk B.U z) :
    (shot S p g z).obj.length = (lineup S.W p (-p)).length := by
  have c := sample_clear S.K cam hz
  have b i := (s.good (i := (p i, -p i)) ⟨range i,scale_neg range i⟩).shows
  have read := (BandFamily.Shows.cfamily b).wire (g := fun i => (g i (z i)).val)
    (.of_forall fun _ => Units.isUnit _)
  have reach := s.toReady.jack_reach c (lineup S.W p (-p))
  rw [jack_flicker c.unit,reachHt,reachHt] at reach
  exact (congrArg FullBand.length read.eq).trans (sub_left_inj.mp reach)

omit [∀ i, (B.arena i).Spry] in
theorem projected_of_cost [DiskErrorBound.{0,1}] [∀ i, PureSpace (ComplexState (B.arena i) t I)]
    {T : ∀ i, Form (ComplexState (B.arena i) t I)}
    (appr : ∀ i, Vec.Appraisal (T i)) (s : S.Pitched P σ) (range : InScale S.N p)
    (cam : Camera B.U F p g) (e : BracketLaw S d H) (fin : B.Narrow (fun i => Word (H i)))
    (budget : InBudget S (fun i z => (picture S p g i z).wire (scaleD (d i)))) :
    Projected S d H p g := by
  let X (z : Ω → ℂ) := (shot S p g z).wire (fun i => scaleD (d i))
  have split := shot_split s range cam
  have reads (z) (hz : OnDisk B.U z) :
      (X z).Shows (returnToLattice d (shot S p g z).obj) :=
    (split.live z hz).shows.wire e.units
  have inside (z) (hz : OnDisk B.U z) :
      (X z).obj ∈ Set.Icc (returnToLattice d (S.bottom I)) (returnToLattice d (S.top I)) := by
    rw [(reads z hz).eq]
    exact e.mem ⟨(split.inside z hz).lo,(split.inside z hz).hi⟩
  have len z w (hz : OnDisk B.U z) (hw : OnDisk B.U w) : (X z).obj.length = (X w).obj.length := by
    rw [(reads z hz).eq,(reads w hw).eq,returnToLattice,returnToLattice,
      length_wire e.units,length_wire e.units,shot_length s range cam hz,shot_length s range cam hw]
  obtain ⟨v,good,small⟩ := disk_approx appr s.trace s.width budget
  let := fin
  let : B.Narrow (fun i => Labels ((H i).all (I × Bool))) :=
    inferInstanceAs (B.Narrow (fun i => I × Bool → Word (H i)))
  obtain ⟨a,ha,showA⟩ := project_disk s.trace s.width
    ((wire_le_wire e.units).mpr s.toReady.bottom_top) (resolved_iff.mp e.covers)
    (fun z hz => (reads z hz).live) inside len (fun _ _ => rfl) good small
  refine ⟨a,ha,fun z hz => ?_⟩
  have m := showA z hz
  dsimp only at m
  rw [(reads _ (half_inside hz)).eq] at m
  exact m

end AbsoluteHodge.Bridge.PP
