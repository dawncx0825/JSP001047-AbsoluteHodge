module
public import Bridge.K1HaarSlot

@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.K1
open OAI.NumberTheory.Transcendence PeriodBounds HodgeBounds AnnularComparison Filter Topology
open scoped Alphabet
variable [Digit] {V : Chapel}

theorem mean_eventually (t : Tent V) {C h : ℝ} (pos : 0 < C) (hh : 0 < h)
    (D M : ℕ) (J T A : ℝ) :
    ∀ᶠ η in 𝓝[>] (0 : ℝ), ∀ᶠ k : ℝ in atTop,
      Real.exp (-(C*k)) / t.c ≤ 1/2 ∧
      ∀ y, meanCost A (surcharge t.c t.c' (C*k)) (billError t D M J T k η y) ≤ h := by
  let f : ℝ := ModeEstimates.fee t D M
  have hη : Tendsto (fun η : ℝ => 2 * Real.sqrt 2 * A * (f * η)) (𝓝[>] 0) (𝓝 0) := by
    simpa using ((show Tendsto (fun x : ℝ => x) (𝓝[>] 0) (𝓝 0) from nhdsWithin_le_nhds).const_mul f).const_mul (2*Real.sqrt 2*A)
  have ck : Tendsto (fun k : ℝ => C * k) atTop atTop := tendsto_id.const_mul_atTop pos
  have small : Tendsto (fun k : ℝ => Real.exp (-(C*k)) / t.c) atTop (𝓝 0) := by
    simpa using (Real.tendsto_exp_neg_atTop_nhds_zero.comp ck).div_const t.c
  filter_upwards [hη.eventually (gt_mem_nhds hh)] with η hfee
  apply (small.eventually (ge_mem_nhds (by norm_num : (0:ℝ) < 1/2))).and
  refine eventually_all.mpr fun y => ?_
  have cost : Tendsto (fun k => billError t D M J T k η y) atTop (𝓝 (f*η)) := by
    simpa [billError,f] using
      (((tendsto_idealFrac (Nat.card (AllReal (V.oneBlock y).rank)) (t.peak (V.oneBlock y))).const_mul
        (J+T)).const_add (f*η))
  have lim : Tendsto (fun k => meanCost A (surcharge t.c t.c' (C*k)) (billError t D M J T k η y))
      atTop (𝓝 (2*Real.sqrt 2*A*(f*η))) := by
    simpa [meanCost,Function.comp_def] using
      (((surcharge_zero t.c t.c').comp ck).mul_const (2*A^2)).add (cost.const_mul (2*Real.sqrt 2*A))
  exact lim.eventually (ge_mem_nhds hfee)

#print axioms mean_eventually
end AbsoluteHodge.Bridge.K1
