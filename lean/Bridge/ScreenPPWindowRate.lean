module
public import Bridge.ScreenPPBeacon

/-! Compute the squared distance to a marker with the radial payment. Bounded errors from the choice of marker vanish after normalization. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.PP

open OAI.NumberTheory.Transcendence.PeriodBounds
open OAI.NumberTheory.Transcendence.Schanuel.MovingFlags
open StateSpace Filter _root_.Topology LimitStates CuspComparison FullBand
open scoped Alphabet

attribute [local instance] FullBandLaws.holds

lemma rate_of_close {α : Type} {l : Filter α} {k x y : α → ℝ} {v : ℝ}
    (g : Tendsto k l atTop) (p : 0 ≤ v)
    (d : ∀ᶠ i in l, 0 ≤ x i ∧ 0 ≤ y i) (e : ∃ C, ∀ᶠ i in l, |x i - y i| ≤ C)
    (h : Tendsto (fun i => x i ^ 2 / Real.log (k i)) l (𝓝 v)) :
    Tendsto (fun i => y i ^ 2 / Real.log (k i)) l (𝓝 v) := by
  obtain ⟨C,c⟩ := e
  have q : Tendsto (fun i => x i / √(Real.log (k i))) l (𝓝 (√v)) := by
    apply h.sqrt.congr'
    filter_upwards [d] with i hi
    rw [Real.sqrt_div (sq_nonneg _), Real.sqrt_sq hi.1]
  have u := faint_const g C
  have a := q.sub u
  have b := q.add u
  rw [sub_zero] at a
  rw [add_zero] at b
  have z : Tendsto (fun i => y i / √(Real.log (k i))) l (𝓝 (√v)) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' a b ?_ ?_
    · filter_upwards [c] with i hi
      rw [← sub_div]
      exact div_le_div_of_nonneg_right (sub_le_comm.mp (abs_le.mp hi).2) (Real.sqrt_nonneg _)
    · filter_upwards [c] with i hi
      rw [← add_div]
      exact div_le_div_of_nonneg_right (by linarith only [(abs_le.mp hi).1]) (Real.sqrt_nonneg _)
  have q' := z.pow 2
  rw [Real.sq_sqrt p] at q'
  apply q'.congr'
  filter_upwards [g.eventually (eventually_ge_atTop 1)] with i hi
  rw [div_pow, Real.sq_sqrt (Real.log_nonneg hi)]

variable [Digit] {Ω : Type} {B : Batch Ω} [B.VanishingBatch] {t : Therm}
    {K : LogScale B.U} {I : Type} [Finite I] {u : LimitStates.Inner Ω}
    {a b : FullBand B t I} {x y : Raw (B.deepIn u) (FullLabels I)} {v : ℝ}

abbrev deepRate (K : LogScale B.U) (u : LimitStates.Inner Ω)
    (x y : Raw (B.deepIn u) (FullLabels I)) (v : ℝ) :=
  Tendsto (fun i => dist (x i) (y i)^2 / Real.log (K.height i.1)) (u.both B.U) (𝓝 v)

lemma deepRate_iff (tr : B.Trace K) (hx : x.Shows (a.fullIn u)) (hy : y.Shows (b.fullIn u)) :
    deepRate K u x y v ↔ a.sq b = algebraMap ℝ _ v := by
  rw [← B.belowIn_eq u, Batch.belowIn_real, ← fullIn_sq, ← hx.sq_eq hy, Raw.sq,
    Scale.eval_tendsto_iff]
  unfold deepRate
  have z : ∀ i : Ω × ℕ, (B.deepIn u).weight i = (Real.log (K.height i.1))⁻¹ :=
    fun i => tr.weight _
  simp only [z, div_eq_mul_inv, mul_comm]
  rfl

def stepRep (B : Batch Ω) (u : LimitStates.Inner Ω) (I : Type) [Finite I] (t : Therm) :
    Raw (B.deepIn u) (FullLabels I) := fun p => (radial p.2).step (B.arena p.1) t 0

lemma step_rate (tr : B.Trace K) (hx : x.Shows (a.fullIn u)) (hb : b.StepAt 0) (p : 0 ≤ v) :
    deepRate K u x (stepRep B u I t) v ↔ a.sq b = algebraMap ℝ _ v := by
  obtain ⟨z,d,hz,hd⟩ := hb
  rw [← deepRate_iff tr hx (hz.fullIn u)]
  have g := K.grows.comp (u.rk B.U).tendsto
  obtain ⟨C,hC⟩ := DigitBand.tail_bounds (ι := I) t.width d
  have e : ∀ᶠ i in u.both B.U, dist ((z.fullIn u) i) (stepRep B u I t i) ≤ C := by
    filter_upwards [(u.rk B.U).tendsto.eventually hd] with i hi
    exact (hC le_rfl (caps_restrict _ (z i.1)) 0).2.2 (hi.low _) (hi.high _)
  constructor
  · apply rate_of_close g p (.of_forall fun _ => ⟨dist_nonneg,dist_nonneg⟩)
    exact ⟨C,e.mono fun i hi => by rw [dist_comm (x i), dist_comm (x i)]; exact (abs_dist_sub_le _ _ _).trans ((dist_comm _ _).le.trans hi)⟩
  · apply rate_of_close g p (.of_forall fun _ => ⟨dist_nonneg,dist_nonneg⟩)
    exact ⟨C,e.mono fun i hi => by rw [dist_comm (x i), dist_comm (x i)]; exact (abs_dist_sub_le _ _ _).trans hi⟩

end AbsoluteHodge.Bridge.PP
