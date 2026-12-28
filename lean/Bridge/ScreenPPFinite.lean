module
public import Bridge.ScreenPPWindow
public import Bridge.ScreenPPReplay
import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Mesh.Devices
import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.SurfaceResults
import OAI.NumberTheory.Transcendence.PeriodBounds.LawsProofs
import OAI.NumberTheory.Transcendence.PeriodBounds.FlagInterpolation.OrientationComparisonProofs
import OAI.NumberTheory.Transcendence.PeriodBounds.AmbientSpace.AmbientProofs
import OAI.NumberTheory.Transcendence.PeriodBounds.DigitBand.CropProofs

/-! Transfer an ambient disk to a sufficiently large finite window using compactness and the maximum principle. Only the final window needs bounded normalized width. -/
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

variable [Digit] {Ω I : Type} [Finite I] {B : Batch Ω} [B.VanishingBatch]
    {t : Therm} {a b : FullBand B t I}
    {X : (Ω → ℂ) → BandFamily B t I} {U V : Ω → DigitBand I}
    {p : ∀ i, ℂ → B.arena i (Labels (U i))}

theorem finite_projection [B.Narrow (fun i => Labels (V i))]
    (le : ∀ i, V i ≤ U i) (hab : a ≤ b) (focus : a.Retains b V)
    (live : ∀ z, OnDisk B.U z → (X z).Live)
    (inside : ∀ z, OnDisk B.U z → (X z).obj ∈ Set.Icc a b)
    (len : ∀ z w, OnDisk B.U z → OnDisk B.U w → (X z).obj.length = (X w).obj.length)
    (hp : ∀ i, Pool t.l t.u 1 (p i))
    (boundary : ∀ w : Ω → ℂ, (∀ i, ‖w i‖ = 1) →
      Raw.Shows (fun i => p i (w i)) ((X w).obj.restrict U))
    (close : ∀ z : Ω → ℂ, (∀ᶠ i in B.U, ‖z i‖ ≤ 1/2) →
      Raw.sq (B := B) (fun i => DigitBand.crop (le i) (p i (z i))) ((X z).restrict V) = 0) :
    FillsOn t.l t.u (fun _ => 1/2) (fun z => (X z).obj.restrict V) := by
  have sub : V ≤ᶠ[B.U] U := .of_forall le
  have fm := focus.enlarge hab sub
  have whole : LimitStates.Retains (Obj.window V) (a.restrict U) (b.restrict U) := by
    rw [LimitStates.Retains,window_restrict _ sub,window_restrict _ sub]
    exact Eq.trans focus (Eq.symm fm)
  have ok (z : Ω → ℂ) (hz : ∀ᶠ i in B.U, ‖z i‖ ≤ 1) : OnDisk B.U z :=
    hz.mono (fun _ h => mem_closedBall_zero_iff.mpr h)
  have lev : Level (fun _ => 1) (fun z => (X z).obj.restrict U) := by
    intro z w hz hw
    have h := fm.sub (inside z (ok z hz)) (inside w (ok w hw))
    exact sub_eq_zero.mp (Eq.trans h (sub_eq_zero.mpr (len w z (ok w hw) (ok z hz))))
      |>.symm
  obtain ⟨q,hq,read⟩ := window_of_rim (fun _ => zero_le_one) le
    (a.band_restrict U) (b.band_restrict U) (restrict_mono U hab) whole hp lev
    (fun w hw => ⟨boundary w hw, (restrict_mono U).mapsTo_Icc
      (inside w (ok w (.of_forall fun i => (hw i).le)))⟩)
  have half : (1:ℝ)/2 ≤ 1 := by norm_num
  have incl := Metric.closedBall_subset_closedBall (x := (0:ℂ)) half
  refine ⟨q,fun i => ⟨(hq i).1.mono incl,fun _ h => (hq i).2 _ (incl h)⟩,fun z hz => ?_⟩
  have hz' := hz.mono fun _ h => h.trans half
  have raw := live_boundary (B := B) (R := fun _ => 1) (fun _ => zero_le_one)
    hp (fun w hw => (boundary w hw).live) hz'
  have crop : Raw.Shows (B := B) (fun i => DigitBand.crop (le i) (p i (z i)))
      ((Raw.obj (B := B) (fun i => p i (z i))).window V) :=
    raw.shows.window (.of_forall fun i => ⟨le i,rfl⟩)
  have agree := (crop.sq_eq ((live z (ok z hz')).shows.restrict V)).symm.trans (close z hz)
  have eq := (Obj.sq_eq_zero_iff_of_mass_le (B.mass_eq _).le).mp agree
  exact ⟨(read z hz').live,(read z hz').eq.trans eq⟩

open OAI.NumberTheory.Transcendence.Schanuel.CAT Metric
open scoped Topology

lemma pool_transfer {A : Arena} [A.FlagInterpolation] [A.Fold] (ht : t.l ≤ t.u) (J : DigitBand I)
    {f g : ℂ → StateSpace A t I} (hf : ContinuousOn f (closedBall 0 1))
    (hg : WHolo g (closedBall 0 1)) (rim : ∀ z, ‖z‖ = 1 → g z = f z) :
    ∃ (K : DigitBand I) (h : J ≤ K) (q : ℂ → A (Labels K)),
      Pool t.l t.u 1 q ∧
      (∀ z, ‖z‖ = 1 → q z = (f z).restrict K) ∧
      ∀ z ∈ closedBall 0 1, dist (DigitBand.crop h (q z)) ((f z).restrict J) ≤
        dist (g z) (f z) + 1 := by
  let D := closedBall (0:ℂ) 1
  let y := fun z => (g z).val
  have cont : ContinuousOn y D := isometry_val.continuous.comp_continuousOn hg.continuousOn
  have sm := AmbientSpace.uniform_restrict ((isCompact_closedBall _ _).image_of_continuousOn cont)
    (Set.image_subset_iff.mpr fun z _ => lives (g z))
  obtain ⟨K,hK,ap⟩ := ((eventually_ge_atTop J).and
    (Metric.tendstoUniformlyOn_iff.mp sm 1 one_pos)).exists
  obtain ⟨q,hq,r⟩ := fill_pool (A := A) zero_le_one ht
    ((lipschitz_restrict K).continuous.comp_continuousOn hf)
    (fun z _ => caps_restrict K (f z))
  refine ⟨K,hK,q,hq,r,fun z hz => ?_⟩
  have sub := (hg.map wMap_val).psh_dist (hq.1.map (AmbientSpace.wMap_embed (t := t) _))
  obtain ⟨w,hw,m⟩ := peak zero_le_one sub (mem_closedBall_zero_iff.mp hz)
  have d : dist (g z).val (AmbientSpace.embed t (q z)) ≤ 1 := by
    refine m.trans ?_
    dsimp only [Function.comp_apply]
    rw [r w hw,Function.comp_apply,← rim w hw]
    exact (ap (y w) ⟨w,mem_closedBall_zero_iff.mpr hw.le,rfl⟩).le
  rw [← AmbientSpace.restrict_le_embed (t := t)]
  refine (AmbientSpace.dist_restrict J (AmbientSpace.embed_lives _) (lives (f z))).trans ?_
  refine (dist_triangle _ (g z).val _).trans ?_
  rw [dist_comm _ (g z).val,add_comm]
  exact add_le_add (isometry_val.dist_eq _ _).le d

end AbsoluteHodge.Bridge.PP
