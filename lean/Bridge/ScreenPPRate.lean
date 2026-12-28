module
public import Bridge.ScreenPPSteady
import OAI.NumberTheory.Transcendence.MumfordTate.Spec.VDisc
import OAI.NumberTheory.Transcendence.MumfordTate.H.VHSChart
import Mathlib.Analysis.Complex.Schwarz

/-! On a disk of positive pitch, the exponential zoom dominates both moving frame matrices. Conjugating the analytic motion therefore gives a lift uniformly close to the identity. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.PP
open OAI.NumberTheory.Transcendence
open Schanuel.MovingFlags Matrix Filter Topology Metric OAI.Analysis
open PeriodBounds PeriodBounds.FlagInterpolation FlagInterpolation.TransverseCharts
open scoped Matrix.Norms.Frobenius ContDiff

variable {Ω I : Type} [Fintype I] [DecidableEq I]
    {u : Ultrafilter Ω} {K D : LogScale u} {b c : ℝ} {w : I → ℤ} {d : Ω → I → ℝ}

lemma pitched_matrix {G : Ω → Matrix I I ℂ} (pitch : Pitch K b D) (hb : 0 < b) (hc : 0 < c)
    (h : K.log.All .mild (matrixGerm u G)) :
    ∀ᶠ i in u, ‖G i‖ ≤ Nat.card I * Real.exp (c * D.height i) := by
  have entry : ∀ᶠ i in u, ∀ j k, ‖G i j k‖ ≤ Real.exp (c * D.height i) := by
    refine eventually_all.mpr fun j => eventually_all.mpr fun k => ?_
    obtain ⟨E,hE,bound⟩ := (K.log.mild_seqGerm (fun i => G i j k)).mp (h j k)
    have little := (isLittleO_log_rpow_atTop (half_pos hb)).bound (div_pos hc hE)
    filter_upwards [bound,pitch.below _ (half_lt_self hb),K.grows.eventually little,
      K.grows.eventually (eventually_gt_atTop 1)] with i hi low l pos
    rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos (Real.log_pos pos),
      abs_of_pos (Real.rpow_pos_of_pos (zero_lt_one.trans pos) _)] at l
    refine hi.trans (Real.exp_le_exp.mpr ?_)
    change E * Real.log _ ≤ _
    calc
      _ ≤ E * (c / E * K.height i ^ (b/2)) := mul_le_mul_of_nonneg_left l hE.le
      _ = c * K.height i ^ (b/2) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left low hc.le
  exact entry.mono fun i hi => norm_le_card (Real.exp_pos _).le hi

lemma zoom_decay (hd : ComparableFrames K w d) (pitch : Pitch K b D) (hb : 0 < b)
    (hc : 0 < c) : Tendsto (fun i => zoomRate (scaleD (d i)) (zoom D c i)) u (𝓝 0) := by
  have left := pitched_matrix pitch hb (show 0 < c/4 by positivity)
    (G := fun i => scaleD (d i)) hd.mild.1
  have inv := hd.mild.2
  rw [FlagInterpolation.gauge,← flicker_inv] at inv
  have right := pitched_matrix pitch hb (show 0 < c/4 by positivity) inv
  have lim := (Real.tendsto_exp_atBot.comp
    (D.grows.const_mul_atTop_of_neg (show -(c/2) < 0 by linarith))).const_mul
    ((Nat.card I : ℝ)^2)
  rw [mul_zero] at lim
  refine squeeze_zero' (.of_forall fun i => by unfold zoomRate zoom; positivity) ?_ lim
  filter_upwards [left,right] with i l r
  dsimp only [Function.comp_apply,zoomRate,zoom] at *
  calc
    _ ≤ Real.exp (-c * D.height i) * (Nat.card I * Real.exp (c/4 * D.height i)) *
        (Nat.card I * Real.exp (c/4 * D.height i)) := by gcongr
    _ = Nat.card I ^ 2 * (Real.exp (-c * D.height i) *
        Real.exp (c/4 * D.height i) * Real.exp (c/4 * D.height i)) := by ring
    _ = _ := by rw [← Real.exp_add,← Real.exp_add]; ring_nf

open MumfordTate.H.VHS

lemma zoom_lift {N : ℕ} {F : Ω → ℂ → Tape ℂ I}
    (scene : Scene u N F) (hd : ComparableFrames K w d)
    (pitch : Pitch K b D) (hb : 0 < b) (hc : 0 < c) :
    ∃ p, InScale N p ∧ ∀ ε : ℝ, 0 < ε →
      ∀ᶠ i in u, ∃ (L : ℂ → Matrix I I ℂ) (U : Matrix I I ℂ),
        Shows (zoomFlag d (zoom D c) F i 0) p U ∧
        ∀ z ∈ closedBall (0:ℂ) 2,
          AnalyticAt ℂ L z ∧ ‖L z - 1‖ < ε ∧ Horizontal (zoomFlag d (zoom D c) F i) z ∧
          push (L z) (zoomFlag d (zoom D c) F i 0) = zoomFlag d (zoom D c) F i z := by
  obtain ⟨p,A,C,hp,h⟩ := scene
  obtain ⟨U,hU,V,hV,h⟩ := Filter.mem_prod_iff.mp h
  obtain ⟨r,hr,sub⟩ := Metric.mem_nhds_iff.mp hV
  refine ⟨p,hp,fun ε he => ?_⟩
  let B := (C+C)/r*C
  have tiny : Tendsto (fun i => zoom D c i * 2) u (𝓝 0) := by
    simpa [zoom] using (Real.tendsto_exp_atBot.comp
      (D.grows.const_mul_atTop_of_neg (neg_neg_of_pos hc))).mul_const 2
  have small := (zoom_decay hd pitch hb hc).mul_const (B*2)
  rw [zero_mul] at small
  filter_upwards [hU,hd.pos,tiny.eventually (gt_mem_nhds hr),small.eventually (gt_mem_nhds he)]
    with i hi pos hi' hs
  let G := scaleD (d i)
  have g : IsUnit G := scaleD_unit pos
  have inv := MumfordTate.Spec.mat_inv_unit g
  let ρ := zoom D c i
  have rp : 0 < ρ := Real.exp_pos _
  let M (z : ℂ) := A i (ρ * z) * (A i 0)⁻¹
  let L z := G⁻¹ * (M z * G)
  have ok (z) (hz : z ∈ ball (0:ℂ) r) := h (show (i,z) ∈ U ×ˢ V from ⟨hi,sub hz⟩)
  obtain ⟨_,h0,b0,center,_⟩ := ok 0 (mem_ball_self hr)
  refine ⟨L,G⁻¹ * A i 0,⟨inv.mul center.unit,?_⟩,?_⟩
  · rw [push_mul,center.eq,zoomFlag,mul_zero]
  intro z hz
  have eq : ‖(ρ:ℂ) * z‖ = ρ * ‖z‖ := by
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos rp]
  have hit : (ρ:ℂ)*z ∈ ball (0:ℂ) r :=
    mem_ball_zero_iff.mpr (eq.trans_lt ((mul_le_mul_of_nonneg_left
      (mem_closedBall_zero_iff.mp hz) rp.le).trans_lt hi'))
  obtain ⟨an,_,_,shown,ho⟩ := ok _ hit
  dsimp only at an ho
  have dz : AnalyticAt ℂ (fun z : ℂ => (ρ:ℂ) * z) z := by fun_prop
  refine ⟨analyticAt_const.mul (((an.comp dz).mul analyticAt_const).mul analyticAt_const),?_,
    MumfordTate.Spec.Pairing.horizontal_push (ho.comp dz) inv,?_⟩
  · have hdif : DifferentiableOn ℂ (A i) (ball 0 r) :=
      fun s h => (ok s h).1.differentiableAt.differentiableWithinAt
    have maps : Set.MapsTo (A i) (ball 0 r) (closedBall (A i 0) (C+C)) := by
      intro s ht
      rw [mem_closedBall,dist_eq_norm]
      exact (norm_sub_le ..).trans (add_le_add (ok s ht).2.1 h0)
    have dist := Complex.dist_le_div_mul_dist_of_mapsTo_ball hdif maps hit
    rw [dist_eq_norm,dist_zero_right,eq] at dist
    have meq : M z - 1 = (A i (ρ*z) - A i 0) * (A i 0)⁻¹ := by
      rw [Matrix.sub_mul,matR center.unit]
    have bnd : ‖M z - 1‖ ≤ B * (ρ * 2) := by
      rw [meq]
      refine (frobenius_norm_mul ..).trans ((mul_le_mul dist b0
        (norm_nonneg _) ((norm_nonneg _).trans dist)).trans ?_)
      have cn := (norm_nonneg _).trans h0
      rw [mul_right_comm _ _ C]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (mem_closedBall_zero_iff.mp hz) rp.le) (by positivity)
    have leq : L z - 1 = G⁻¹ * ((M z - 1) * G) := by
      rw [Matrix.sub_mul,one_mul,Matrix.mul_sub,matL g]
    rw [leq]
    refine lt_of_le_of_lt ((frobenius_norm_mul ..).trans
      (mul_le_mul_of_nonneg_left ((frobenius_norm_mul ..).trans
        (mul_le_mul_of_nonneg_right bnd (norm_nonneg G))) (norm_nonneg _))) ?_
    exact lt_of_eq_of_lt (show _ = zoomRate G ρ * (B*2) by unfold zoomRate; ring) hs
  · have aux : push (M z) (F i 0) = F i (ρ*z) := by
      unfold M
      rw [← center.eq,push_mul,push_left center.unit,shown.eq]
    change push (G⁻¹ * (M z * G)) (push G⁻¹ (F i (ρ * (0:ℂ)))) = push G⁻¹ (F i (ρ*z))
    rw [mul_zero,push_mul,push_mul,push_right g,aux]

end AbsoluteHodge.Bridge.PP
