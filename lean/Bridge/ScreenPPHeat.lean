module
public import Bridge.ScreenPPJolt
public import Bridge.ScreenPPGrid
import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Mesh.Devices
import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.SurfaceResults
import OAI.NumberTheory.Transcendence.PeriodBounds.LawsProofs
import OAI.NumberTheory.Transcendence.PeriodBounds.FlagInterpolation.OrientationComparisonProofs
public import OAI.NumberTheory.Transcendence.PeriodBounds.Arena.CalculusProofs
public import OAI.NumberTheory.Transcendence.PeriodBounds.FlagInterpolation.ShearDefect

/-! A controlled seed and its marked grid supply the uniform positive length.
Apply the two-state shear estimate directly to the visible red state, then
use the resulting bound to construct a device from its assignments. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.PP
open OAI.NumberTheory.Transcendence.PeriodBounds
open OAI.NumberTheory.Transcendence.Schanuel.MovingFlags
open StateSpace Filter _root_.Topology LimitStates CuspComparison FlagInterpolation FullBand

attribute [local instance] Arena.Facts.holds FullBand.Numeric.holds StateLaws.holds StepMotion.holds
  ShearOne.of_prerequisites

variable [Digit]
    {ι : Type} {B : Batch ι} [B.VanishingBatch] {t : Therm}
    {k : LogScale B.U} {a : Activation B} {W : Square B t}

lemma red_shows (ha : a.ActivatedSeed k) (ht : 0 < t.width) :
    (a.red t).Shows (a.R t) := by
  obtain ⟨_,m,h,seed⟩ := ha
  obtain ⟨v,hv,eq⟩ := seed.red t ht
  obtain ⟨bright,red,_⟩ := (radiance.applies h t).real hv
  obtain ⟨_,vis⟩ := bright.1.visibility
  rw [Activation.R,eq]
  exact (FullBand.maxwell_live (Eventually.of_forall fun i => (vis i).1.atUnit)
    (Eventually.of_forall red)).shows

-- Adapted from OpenAI/math, PeriodBounds/FlagInterpolation/ShearDefect.lean.
-- Use the original shear estimate on the two displayed states.
lemma heat_bound (ha : a.ActivatedSeed k) (ht : 0 < t.width) (mark : a.Mark W)
    (s : ℝ) :
    B.eval (fun i => CuspComparison.jolt (a.red t i) (Real.exp (-(k.height i ^ s))) ^ 2) ≤
      algebraMap ℝ _ t.width * hot k W s := by
  let r i := k.height i ^ s
  have est := sq_glare (B.M t) (a.R t) r
  have shown := (B.shows_m t).tensor (red_shows ha ht)
  have unit : ∀ᶠ i in B.U, IsUnit (blockLower Unit (Real.exp (-r i))) :=
    Eventually.of_forall fun _ => isUnit_blockLower ..
  rw [← (shown.act unit).sq shown, ← D_toComplex] at est
  rw [hot,mark.marker_eq,mark.red_eq,Activation.RC,dial_toComplex]
  exact est

theorem cover (ha : a.ActivatedSeed k) (ht : 0 < t.width) (mark : a.Mark W)
    {s b : ℝ} (hs : 0 < s) (le : s ≤ b) (hb : b < 1) :
    algebraMap ℝ _ (2 * t.width * floor b) ≤ hot k W s := by
  have wt := ha.1
  have upper := heat_bound ha ht mark s
  obtain ⟨_,m,h,seed⟩ := ha
  obtain ⟨v,hv,eq⟩ := seed.red t ht
  have bound := jolt_bound h hv ht (hs.le.trans le) hb
  let c := t.width * √((1-b)/4) / 8
  have gap := sub_pos.mpr hb
  have fee : floor b ≤ (1-b)/512 := by
    rw [floor,ite_eq_left hb]
    exact (min_le_right _ _).trans (by gcongr; norm_num)
  have cheap : t.width * (2 * t.width * floor b) ≤ c^2 := by
    have step := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left fee (mul_pos two_pos ht).le) ht.le
    unfold c
    rw [div_pow,mul_pow,Real.sq_sqrt (by positivity)]
    exact step.trans_eq (by ring)
  have pos : 0 < algebraMap ℝ (Ht B.U) t.width := by
    simpa using (algebraMap_strictMono (Ht B.U) ht)
  have scalar : B.eval (fun i => c ^ 2 * Real.log (k.height i)) = algebraMap ℝ _ (c ^ 2) :=
    B.eval_tendsto_iff.mpr <| tendsto_const_nhds.congr fun i => by
      rw [mul_left_comm, wt.weight_log, mul_one]
  apply (mul_le_mul_iff_right₀ pos).mp
  rw [← map_mul]
  refine ((algebraMap_strictMono _).monotone cheap).trans ?_
  rw [← scalar]
  refine le_trans ?_ upper
  apply B.eval_mono
  filter_upwards [bound] with i hi
  rw [eq,← Real.sq_sqrt (wt.log_pos i).le,← mul_pow]
  refine pow_le_pow_left₀ (by positivity) (hi _ (Real.exp_pos _) ?_ ?_) _
  · exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (Real.rpow_nonneg (wt.pos i).le _))
  · rw [one_div, Real.log_inv, Real.log_exp, neg_neg, one_mul]
    exact Real.rpow_le_rpow_of_exponent_le (wt.one_lt i).le le

open HodgeBounds SchwarzBounds

def Device.of_activation [FullBand.Core] {V : Chapel} {Z : Type} {z : Z}
    {S : Scale ℕ} {k : LogScale S.U} {N : ℕ} {hi : ℝ} {d : ℕ → Hour V Z}
    (arch : ℕ → Arena) (pick : ∀ i, (d i).Choice z)
    (marks : ∀ i, Motifs V (arch i)) (W : Square ⟨S,arch⟩ Therm.front)
    [Batch.VanishingBatch ⟨S,arch⟩] (c : ℝ)
    (lamps : Splits → Lamp ⟨S,arch⟩ Therm.front)
    (assign : SimultaneousAssignments k N W c lamps)
    {a : Activation ⟨S,arch⟩} (ha : a.ActivatedSeed k) (mark : a.Mark W) :
    Device d k N hi z where
  arch := arch
  pick := pick
  marks := marks
  W := W
  fervent := inferInstance
  c := c
  lamps := lamps
  assign := assign
  cover _ hs le hb := PP.cover ha (sub_pos.mpr Therm.front_lt) mark hs le hb

omit [Digit] in
theorem grid_assignment_bounds [OriginalSpaceLaws] : GridAssignmentBounds where
  covers := by
    intro _ _ _ _ ha _ ht _ mark _ _ hs le hb
    exact cover ha ht mark hs le hb

end AbsoluteHodge.Bridge.PP
