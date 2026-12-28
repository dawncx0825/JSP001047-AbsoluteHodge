module
public import Bridge.ScreenPPFinite
import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Mesh.Devices
import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.SurfaceResults
import OAI.NumberTheory.Transcendence.PeriodBounds.LawsProofs
import OAI.NumberTheory.Transcendence.PeriodBounds.FlagInterpolation.OrientationComparisonProofs
import OAI.NumberTheory.Transcendence.PeriodBounds.AmbientSpace.AmbientProofs
import OAI.NumberTheory.Transcendence.PeriodBounds.DigitBand.CropProofs

/-! Project a disk of states to a finite window. The absolute error of one in the ambient metric vanishes after normalization by the signal scale. -/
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
variable [Digit] {Ω I : Type} [Finite I] {B : Batch Ω} [B.VanishingBatch]
    {t : Therm} {S : Station B t} {a b : FullBand B t I}
    {X : (Ω → ℂ) → BandFamily B t I} {V : Ω → DigitBand I}
    {f g : ∀ i, ℂ → StateSpace (B.arena i) t I}

lemma signal_zero (tr : B.Trace S.K) (tw : 0 < t.width)
    {d e : Ω → ℝ} (hd : ∀ᶠ i in B.U, 0 ≤ d i ∧ d i ≤ e i + 1)
    (he : Tendsto (fun i => e i / unitScale S i) B.U (𝓝 0)) :
    B.eval (fun i => d i ^ 2) = 0 := by
  apply B.toScale.eval_eq_zero_iff.mpr
  have tend := (((he.pow 2).mul_const (t.width ^ 2)).const_mul 2).add
    (tr.weight_tendsto.const_mul 2)
  simp only [ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,zero_mul,mul_zero,zero_add] at tend
  refine squeeze_zero' (.of_forall fun i => mul_nonneg (B.nonneg _) (_root_.sq_nonneg _)) ?_ tend
  filter_upwards [hd] with i hi
  have mul : (e i / unitScale S i) ^ 2 * t.width ^ 2 = B.weight i * e i ^ 2 := by
    rw [unitScale,div_pow,mul_pow,Real.sq_sqrt (tr.log_pos _).le,tr.weight]
    have hl := tr.log_pos i
    field_simp
  rw [mul]
  calc
    _ ≤ B.weight i * (2 * e i ^ 2 + 2) := mul_le_mul_of_nonneg_left
      ((pow_le_pow_left₀ hi.1 hi.2 2).trans (by nlinarith [_root_.sq_nonneg (e i - 1)])) (B.nonneg _)
    _ = _ := by ring

theorem project_disk [B.Narrow (fun i => Labels (V i))]
    (tr : B.Trace S.K) (tw : 0 < t.width) (hab : a ≤ b) (focus : a.Retains b V)
    (live : ∀ z, OnDisk B.U z → (X z).Live)
    (inside : ∀ z, OnDisk B.U z → (X z).obj ∈ Set.Icc a b)
    (len : ∀ z w, OnDisk B.U z → OnDisk B.U w → (X z).obj.length = (X w).obj.length)
    (read : ∀ z i, X z i = f i (z i))
    (good : ∀ᶠ i in B.U, ContinuousOn (f i) (closedBall 0 1) ∧
      WHolo (g i) (closedBall 0 1) ∧ ∀ z, ‖z‖ = 1 → g i z = f i z)
    (small : ∀ z : Ω → ℂ, (∀ᶠ i in B.U, ‖z i‖ ≤ 1/2) →
      Tendsto (fun i => dist (g i (z i)) (f i (z i)) / unitScale S i) B.U (𝓝 0)) :
    FillsOn t.l t.u (fun _ => 1/2) (fun z => (X z).obj.restrict V) := by
  let ok i := ContinuousOn (f i) (closedBall 0 1) ∧ WHolo (g i) (closedBall 0 1) ∧
    ∀ z, ‖z‖ = 1 → g i z = f i z
  have choose_one i :
      ∃ (K : DigitBand I) (h : V i ≤ K) (q : ℂ → B.arena i (Labels K)),
        Pool t.l t.u 1 q ∧ (ok i →
          (∀ z, ‖z‖ = 1 → q z = (f i z).restrict K) ∧
          ∀ z ∈ closedBall 0 1, dist (DigitBand.crop h (q z)) ((f i z).restrict (V i)) ≤
            dist (g i z) (f i z) + 1) := by
    by_cases h : ok i
    · obtain ⟨K,k,q,hq,s⟩ := pool_transfer t.le (V i) h.1 h.2.1 h.2.2
      exact ⟨K,k,q,hq,fun _ => s⟩
    · exact ⟨V i,le_rfl,fun _ => (B.arena i).anchor _ t.l,
        ⟨WHolo.const ..,fun _ _ => Arena.caps_anchor _ le_rfl t.le⟩,fun a => False.elim (h a)⟩
  choose K h q hq e using choose_one
  refine finite_projection h hab focus live inside len hq ?_ ?_
  · intro w hw
    have ev : OnDisk B.U w := .of_forall fun i => mem_closedBall_zero_iff.mpr (hw i).le
    refine ((live w ev).shows.restrict K).congr_eventually ?_
    filter_upwards [good] with i hi
    change (X w i).restrict (K i) = q i (w i)
    rw [read,(e i hi).1 _ (hw i)]
  · intro z hz
    apply signal_zero tr tw _ (small z hz)
    filter_upwards [good,half_inside hz] with i hi zi
    refine ⟨dist_nonneg,?_⟩
    dsimp only [BandFamily.restrict]
    rw [read]
    exact (e i hi).2 _ zi

end AbsoluteHodge.Bridge.PP
