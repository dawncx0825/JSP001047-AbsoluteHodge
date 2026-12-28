module
public import Bridge.ScreenPPSlide
import Bridge.OrbitFrameTiny
import Mathlib.Analysis.Complex.Schwarz

/-! Schwarz estimates for the bounded analytic frame give uniform control of
the active flag near the center. Stability then gives the central reading
after a single specialization of a wide band. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.PP
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.PeriodBounds
open OAI.NumberTheory.Transcendence.Schanuel.MovingFlags
open HodgeBounds SchwarzBounds DigitWindows LimitStates Filter _root_.Topology
open Matrix Metric FlagInterpolation
open scoped Matrix.Norms.Frobenius

variable {S : Scale ℕ} {k : LogScale S.U} {N : ℕ}
    {n : Type} [Fintype n] [DecidableEq n]
    {F : ℕ → ℂ → Tape ℂ n} {u : Ultrafilter ℕ}

lemma scene_motion (scene : Scene u N F) :
    ∃ (r : ℝ) (_ : 0 < r) (B : ℝ) (M : ℕ → ℂ → Matrix n n ℂ),
      ∀ᶠ i in u, ∀ z ∈ ball (0:ℂ) r,
        Fits N (F i z) ∧ push (M i z) (F i 0) = F i z ∧
        ‖M i z - 1‖ ≤ B * ‖z‖ := by
  obtain ⟨d,A,C,hd,h⟩ := scene
  obtain ⟨U,hU,V,hV,h⟩ := Filter.mem_prod_iff.mp h
  obtain ⟨r,hr,sub⟩ := Metric.mem_nhds_iff.mp hV
  refine ⟨r,hr,(C+C)/r*C,fun i z => A i z * (A i 0)⁻¹,?_⟩
  filter_upwards [hU] with i hi
  have ok (z) (hz : z ∈ ball (0:ℂ) r) := h (show (i,z) ∈ U ×ˢ V from ⟨hi,sub hz⟩)
  intro z hz
  obtain ⟨_,_,_,shown,_⟩ := ok z hz
  obtain ⟨_,h0,b0,center,_⟩ := ok 0 (mem_ball_self hr)
  refine ⟨shown.fits_iff.mpr hd,?_,?_⟩
  · rw [← center.eq,push_mul,push_left center.unit,shown.eq]
  have hdif : DifferentiableOn ℂ (A i) (ball 0 r) :=
    fun s hs => (ok s hs).1.differentiableAt.differentiableWithinAt
  have maps : Set.MapsTo (A i) (ball 0 r) (closedBall (A i 0) (C+C)) := by
    intro s hs
    rw [mem_closedBall,dist_eq_norm]
    exact (norm_sub_le ..).trans (add_le_add (ok s hs).2.1 h0)
  have dist := Complex.dist_le_div_mul_dist_of_mapsTo_ball hdif maps hz
  rw [dist_eq_norm,dist_zero_right] at dist
  have eq : A i z * (A i 0)⁻¹ - 1 = (A i z - A i 0) * (A i 0)⁻¹ := by
    rw [Matrix.sub_mul,matR center.unit]
  rw [eq,mul_right_comm _ C]
  exact (Matrix.frobenius_norm_mul ..).trans
    (mul_le_mul dist b0 (norm_nonneg _) ((norm_nonneg _).trans dist))

lemma scene_nearby (scene : Scene S.U N F) {d : ℝ} (hd : 0 < d) {s : ℕ → ℂ}
    (hs : ∀ᶠ i in S.U, ‖s i‖ ≤ Real.exp (-(d+1) * k.height i)) (ξ : Splits) :
    Fits N (fuse S.U fun i => F i 0) ∧ Fits N (fuse S.U fun i => F i (s i)) ∧
    Nearby k ξ d 0 (fuse S.U fun i => F i 0) (fuse S.U fun i => F i (s i)) := by
  obtain ⟨r,hr,B,M,h⟩ := scene_motion scene
  have small := (Real.tendsto_exp_neg_atTop_nhds_zero.comp
    (k.grows.const_mul_atTop (show 0 < d+1 by positivity))).eventually (gt_mem_nhds hr)
  have ok := (h.and (hs.and small)).mono fun i hi =>
    hi.1 (s i) (mem_ball_zero_iff.mpr (hi.2.1.trans_lt (by
      simpa only [Function.comp_apply,neg_mul] using hi.2.2)))
  refine ⟨fuse_fits (h.mono fun _ hi => (hi _ (mem_ball_self hr)).1),
    fuse_fits (ok.mono fun _ hi => hi.1),matrixGerm S.U (fun i => M i (s i)),?_,?_⟩
  · rw [← fuse_push]
    exact fuse_congr (ok.mono fun _ hi => hi.2.1)
  intro a b
  let L := (Matrix.entryLinearMap ℂ ℂ a b).toContinuousLinearMap
  obtain ⟨K,hK,hL⟩ := L.bound
  have lim := (Real.tendsto_exp_atTop.comp k.grows).eventually (eventually_ge_atTop (K * B))
  rw [← matrixGerm_one S.U,← matrixGerm_sub]
  change k.Bound (seqGerm S.U fun i => L (M i (s i) - 1)) (-d)
  rw [k.bound_seqGerm]
  filter_upwards [ok,lim,hs] with i hi hi' hsi
  refine (hL _).trans ?_
  calc
    _ ≤ K * (B * ‖s i‖) := mul_le_mul_of_nonneg_left hi.2.2 hK.le
    _ = K * B * ‖s i‖ := by ring
    _ ≤ Real.exp (k.height i) * Real.exp (-(d + 1) * k.height i) :=
      mul_le_mul hi' hsi (norm_nonneg _) (Real.exp_pos _).le
    _ = Real.exp (-d * k.height i) := by rw [← Real.exp_add]; congr 1; ring

variable [Digit] [FullBand.Core]

lemma centered_of_scene (t : Tint S k N) (x : Score S n) (scene : Scene S.U N F)
    (eq : fuse S.U (fun i => F i 0) = x.F) (hg : Fits N x.G) :
    Centered t x F := by
  obtain ⟨d,hd⟩ := exists_gt (max t.c 0)
  have pos := (le_max_right ..).trans_lt hd
  refine ⟨d+1,by positivity,fun s hs => ?_⟩
  obtain ⟨h0,hf,hnear⟩ := scene_nearby scene pos hs t.ξ
  rw [eq] at h0 hnear
  symm
  apply t.lights.stable (X := x.pack) (Y := (slice x F s).pack) _ _ rfl ((le_max_left ..).trans_lt hd)
  · have h (j : Fin 3) : Nearby k t.ξ d j x.G x.G := by
      refine ⟨1,push_one _,fun i a => ?_⟩
      rw [sub_self,Matrix.zero_apply]
      apply OrbitFrame.tiny_mist _ _ _ pos
      change k.Tiny (seqGerm S.U (fun _ => (0:ℂ)))
      rw [k.tiny_seqGerm]
      exact fun _ _ => Eventually.of_forall fun _ => by rw [norm_zero]; positivity
    intro j
    fin_cases j
    · exact hnear
    · exact h _
    · exact h _
  · intro j
    fin_cases j
    · exact h0
    · exact hg
    · exact hg
  · intro j
    fin_cases j
    · exact hf
    · exact hg
    · exact hg

namespace Device

variable {V : Chapel} {Z : Type} {a : ℕ → Hour V Z} {lo hi C : ℝ}
    {O : Type*} (D : O → ∀ z, Device a k N hi z) (x : Output a S n)
    (r : ℕ → Region) [S.Brief r]

theorem post_of_scene (tr : S.Trace k)
    (A : World D lo → ℕ → ℂ → Tape ℂ n)
    (scene : ∀ w, Scene S.U N (A w))
    (eq : ∀ w, fuse S.U (fun i => A w i 0) = (w.output x).F)
    (hg : ∀ w : World D lo, Fits N (w.output x).G)
    (moves : ∀ w : World D lo, w.tint.L.Slides k N)
    (width : ∀ w : World D lo, ∃ M, InScale M (w.output x).wt ∧ Wide w.tint.B N M r)
    (pre : (staging D lo C).Pre (fun p =>
      p.1.tint.reading (slice (p.1.output x) (A p.1) p.2.s) r)) :
    (staging D lo C).Post (fun w => w.tint.reading (w.output x) r) := by
  refine post_of_fills D x r tr A ?_
    (fun w => centered_of_scene w.tint _ (scene w) (eq w) (hg w)) pre
  intro w
  obtain ⟨_,hw,wide⟩ := width w
  exact fills_of_slides D x r (moves w) hw wide (scene w) (hg w)

end Device

end AbsoluteHodge.Bridge.PP
