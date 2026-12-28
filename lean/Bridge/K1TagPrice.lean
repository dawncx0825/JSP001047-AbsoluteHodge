module
public import Bridge.K1TagGeometry
public import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.FourierGates.WindowScheduleOps

/-! Quantitative estimate for repeating a register with the two neutral
axes used in the Fourier amplifier. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.K1
open OAI.NumberTheory.Transcendence PeriodBounds HodgeBounds FourierGates
open Schanuel Schanuel.Presentation VolumeComparison TensorArrays Matrix Filter Topology

lemma cooling {K : Type} [Field K] (a : PrescribedBranch K) (w : Board ℕ) (k P : ℝ)
    (h : w.Speed) : Tendsto (fun i => Rig.fee a w i k P) atTop (𝓝 0) := by
  have rate := ((h.log_fee a).const_mul ((4 * (2 * P + 1) * (P+1)) * k)).div_const (Real.log 2)
  rw [mul_zero,zero_div] at rate
  apply rate.congr'
  exact Eventually.of_forall fun i => by simp only [Rig.fee,Real.logb];ring

lemma log_size {d m P : ℕ} (hd : 2 ≤ d) (hm : 1 ≤ m) (hp : m ≤ P) :
    Real.logb 2 (((m*d : ℕ) : ℝ) * ((m*d : ℕ) : ℝ)) ≤
      2 * (P + 1 : ℝ) * Real.logb 2 d := by
  have bound : m * d ≤ d ^ (P + 1) := by
    rw [pow_succ]
    exact Nat.mul_le_mul_right _ (hp.trans ((Nat.lt_two_pow_self).le.trans
      (Nat.pow_le_pow_left hd _)))
  have pos : 0 < ((m*d : ℕ) : ℝ) := by exact_mod_cast Nat.mul_pos hm (by omega)
  have le : Real.log ((m*d : ℕ) : ℝ) ≤ (P+1 : ℝ) * Real.log d := by
    have h := Real.log_le_log pos (Nat.cast_le (α := ℝ) |>.mpr bound)
    simpa only [Nat.cast_pow,Real.log_pow,Nat.cast_add,Nat.cast_one] using h
  rw [Real.logb,Real.logb,Real.log_mul pos.ne' pos.ne',← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (Real.log_nonneg (by norm_num))
  linarith

lemma tag_price {m d P : ℕ} (hd : 2 ≤ d) (hm : 1 ≤ m) (hp : m ≤ P)
    {k t x : ℝ} (hk : 1 ≤ k) (ht : 0 ≤ t) (hx : x ≤ t * (P * k)) :
    2 * ((2 * x + t) * Real.logb 2 (((m*d : ℕ) : ℝ) * ((m*d : ℕ) : ℝ))) ≤
      (4 * (2 * P + 1 : ℝ) * (P+1)) * k * t * Real.logb 2 d := by
  have hx' : 2 * x + t ≤ (2 * P + 1 : ℝ) * k * t := by
    nlinarith [mul_le_mul_of_nonneg_left hk ht]
  have nonneg : 0 ≤ Real.logb 2 (((m*d : ℕ) : ℝ) * ((m*d : ℕ) : ℝ)) := by
    apply Real.logb_nonneg (by norm_num)
    exact one_le_mul_of_one_le_of_one_le (by exact_mod_cast Nat.mul_pos hm (by omega))
      (by exact_mod_cast Nat.mul_pos hm (by omega))
  calc
    _ ≤ 2 * (((2 * P + 1 : ℝ) * k * t) * (2 * (P + 1 : ℝ) * Real.logb 2 d)) := by
      exact mul_le_mul_of_nonneg_left (mul_le_mul hx' (log_size hd hm hp) nonneg
        (by positivity)) (by norm_num)
    _ = _ := by ring

def PanelQuote : Prop :=
  ∀ (o : Wheel) (c : Clay) (s t : c.Ink) {Y : Type} [Fintype Y] [Nonempty Y]
    (A : Matrix Y c.Var ℂ) (ha : Surj A),
    |o.vol (c.panel s A ha) - o.vol (c.panel t A ha)| ≤
      2 * ((2 * max s.portLayout.rad t.portLayout.rad + o.t) *
        Real.logb 2 ((c.number : ℝ) * c.number))

set_option maxHeartbeats 1100000 in
theorem tag_prices (quotePanel : PanelQuote) : TagPrices where
  small := cooling
  estimate := by
    intro K _ X r a w i E _ _ k P L hk hp hf
    have h0 : 0 ≤ (P : ℝ) * k := by positivity
    have ht := (tick_pos i).le
    have hc : (r.cable a w).Format L (P*k) := ⟨trivial,trivial,hf⟩
    refine ⟨stamp_rad _ (mul_nonneg ht h0) (fun _ => hf.rad_le h0 tick i ht),
      stamp_rad _ (mul_nonneg ht h0) (fun _ => hc.rad_le h0 tick i ht), ?_, ?_⟩
    · intro o s t Y _ _ A ha hd ho hs ht'
      let u := splitStamp r a w i E s
      rw [← split_panel r a w i E s A ha]
      apply (quotePanel o _ u t _ _).trans
      have count : (r.narrow a w i E).number = Fintype.card E * (a.d * w.N i) := by
        change Fintype.card (E × Fin (w.N i) × Fin a.d) = _
        simp only [Fintype.card_prod,Fintype.card_fin]
        rw [Nat.mul_comm (w.N i)]
      rw [count,ho]
      simpa only [Rig.fee,Nat.cast_mul] using tag_price hd Fintype.card_pos hp hk ht
        (max_le (show u.portLayout.rad ≤ _ from hs) ht')
    · intro s
      exact ⟨splitStamp r a w i E s, rfl, fun _ _ => split_panel r a w i E s _ _⟩

end AbsoluteHodge.Bridge.K1
