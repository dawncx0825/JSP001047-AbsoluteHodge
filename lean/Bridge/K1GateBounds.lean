module
public import Bridge.K1Warp
import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.CompositeHeights.Counter
import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.PuiseuxBounds.Stock
import OAI.NumberTheory.Transcendence.Arith.AlgHeight.Basic

/-! Height guarantees for a whole chapel. First choose the vertical
radius. The remaining constants may depend on the finite vertex list
and its depth but are independent of the level and number of gates. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.K1
open OAI.NumberTheory.Transcendence PeriodBounds HodgeBounds CompositeHeights
open PuiseuxBounds Real Arith

theorem strong_height : Strong :=
  strongHeight_holds (PuiseuxBounds.Principle.of_prerequisites root_law)

variable [Digit] {V : Chapel} {I : Type} {a : Hour V I} {W : Sites V}
    {σ : qbar →+* ℂ} {M : ℝ} {T : Finset V.A}

omit [Digit] in
private lemma gap_exp {x M : ℝ} (hx : 0 ≤ x) (h : 1 ≤ M*x) : exp (-M) ≤ x := by
  rw [exp_neg,inv_le_iff_one_le_mul₀ (exp_pos _),mul_comm x]
  exact h.trans (mul_le_mul_of_nonneg_right (le_trans (by linarith : M ≤ M+1)
    (add_one_le_exp _)) hx)

private lemma chapel_box (hm : 0 ≤ M) (center : Center a T M σ) (sit : Sit a W M σ) :
    Box V.sheet (baseKit V) W a.b a.u T σ M := by
  have me : M ≤ exp M := le_trans (by linarith : M ≤ M+1) (add_one_le_exp _)
  refine ⟨hm,?_,?_,?_,fun h x hx => (center.base h x hx).trans me⟩
  · intro i x hx
    cases x with
    | none => simp [Build.atPt,baseKit,exp_pos M |>.le]
    | some x => exact (sit.norm i x hx).trans me
  · intro i x hx d hd ne
    cases x with
    | none =>
      change exp (-M) ≤ ‖σ (a.b 0) - σ (a.b d)‖
      rw [map_zero,map_zero,zero_sub,norm_neg]
      exact gap_exp (norm_nonneg _) (center.holes i d hd (Ne.symm ne))
    | some x => exact gap_exp (norm_nonneg _) (sit.holes i x hx d hd)
  · intro i n
    rw [exp_nat_mul]
    exact (center.arc i n).trans (pow_le_pow_left₀ hm me _)

private def stage_rates (V : Chapel) (g : Gear V.A) (M : ℝ) : Rates V where
  rs := g.rs M
  C := g.C
  H := g.H M
  localCost v b := g.fix v b * baseCost V v
  rs_pos := g.rs_pos M
  H_pos := g.H_pos M
  localCost_nonneg v b := mul_nonneg (g.fix_nonneg v b) (baseCost_nonneg V v)

private lemma load_le {c : ℝ} (hc : 0 < c) (size : ∀ n, log (warp V n).val ≤ c * (1+n))
    (L : Roster V) (n : ℕ) (a : Hour V I) (T : Finset V.A) :
    (L.rig a (warp V n)).load T ≤ (1+c) * fund a n T := by
  unfold Rig.load fund
  change 1 + (∑ x ∈ T, height (a.b x)) + log (warp V n).val + arcCost a.u ≤ _
  have h : 0 ≤ ∑ x ∈ T, height (a.b x) :=
    Finset.sum_nonneg fun _ _ => height_nonneg _
  nlinarith [size n,arcCost_nonneg a.u]

theorem guidance (V : Chapel) : Guidance V := by
  obtain ⟨c,hc,size⟩ := warp_size V
  obtain ⟨span,span_ok⟩ := strong_height.span V.sheet (baseKit V)
  refine ⟨span.T,fun M₀ hm₀ => ⟨span.rw M₀,span.rw_pos _,span.rw_le _,?_⟩⟩
  intro W t
  obtain ⟨g,works⟩ := span_ok W t
  refine ⟨g.T,((g.C : ℝ)+1)*(1+c),by positivity,fun M hm => ⟨stage_rates V g M,?_⟩⟩
  intro I a clean watch boxes n e L B he ok budget
  subst e
  have good := warp_good V clean ok
  obtain ⟨st,paid⟩ := works _ good
  refine ⟨st,good.tip strong_height V.sheet,?_,?_,paid.still⟩
  · intro K _ _ φ covers
    obtain ⟨w,store,ac⟩ := paid.cash φ covers
    refine ⟨w,store,ac.total.trans ?_,fun σ h => ac.control (chapel_box hm
      (boxes σ h).2.1 (boxes σ h).2.2),?_⟩
    · rw [mul_assoc] at budget
      have hl := load_le hc size L n a g.T
      refine (mul_le_mul (le_add_of_nonneg_right zero_le_one) hl ?_ (by positivity)).trans budget
      unfold Rig.load
      exact add_nonneg (add_nonneg (add_nonneg zero_le_one
        (Finset.sum_nonneg fun _ _ => height_nonneg _)) (log_natCast_nonneg _)) (arcCost_nonneg _)
    · intro straight v σ
      refine (ac.fixed straight v σ).trans ?_
      unfold Rates.localMax
      change g.fix v a.b * _ ≤ (g.fix v a.b * baseCost V v) * _
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (warp_strain V n v) (g.fix_nonneg ..)
  · intro σ h s z hs nz hz
    obtain ⟨h₀,h₁,h₂⟩ := boxes σ h
    have empty : Sit a (fun _ => ∅) M₀ σ := ⟨by simp,by simp⟩
    exact paid.bloom (chapel_box hm₀ h₀ empty) (chapel_box hm h₁ h₂) hs nz hz

omit [Digit] in
theorem gate_bounds : GateBounds := fun V => ⟨warp_size V,guidance V⟩

end AbsoluteHodge.Bridge.K1
