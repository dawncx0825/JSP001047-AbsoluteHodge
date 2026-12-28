module
public import Bridge.ScreenPPRead

/-! Choice of a common sequence of exponents outside the exceptional sets. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.PP

open OAI.NumberTheory.Transcendence.PeriodBounds HodgeBounds SchwarzBounds Filter _root_.Topology

lemma select {lo hi : ℝ} (h : lo < hi) (s : Set ℝ) (hs : s.Countable) :
    ∃ b ∈ Set.Ioo lo hi, b ∉ s := by
  rw [← Set.not_subset]
  intro sub
  have e := Cardinal.le_aleph0_iff_set_countable.mpr (hs.mono sub)
  rw [Cardinal.mk_Ioo_real h] at e
  exact Cardinal.aleph0_lt_continuum.not_ge e

lemma prefix_exponents {lo hi : ℝ} (h : lo < hi) :
    ∃ e : ℕ → ℝ, (∀ n, e n ∈ Set.Icc lo hi) ∧
    ∀ (u : Ultrafilter ℕ) (p : ℕ → ℕ), Tendsto p u atTop →
    ∀ b ∈ Set.Ioo lo hi, ∃ ix : ℕ → ℕ, (∀ᶠ i in u, ix i < p i) ∧
      Tendsto (e ∘ ix) u (𝓝 b) := by
  classical
  let : Nonempty (Set.Icc lo hi) := ⟨⟨lo,le_rfl,h.le⟩⟩
  let d := TopologicalSpace.denseSeq (Set.Icc lo hi)
  let e n := (d n).val
  refine ⟨e,fun n => (d n).property,?_⟩
  intro u p hp b hb
  have approx (i : ℕ) : ∃ m : ℕ, 0 < p i → m < p i ∧
      ∀ j < p i, dist b (e m) ≤ dist b (e j) := by
    by_cases big : 0 < p i
    · obtain ⟨m,hm,hmin⟩ := (Finset.range (p i)).exists_min_image
        (fun j => dist b (e j)) ⟨0, Finset.mem_range.mpr big⟩
      exact ⟨m,fun _ => ⟨Finset.mem_range.mp hm,fun j hj => hmin _ (Finset.mem_range.mpr hj)⟩⟩
    · exact ⟨0,fun t => (big t).elim⟩
  choose ix hx using approx
  refine ⟨ix,(hp.eventually (eventually_gt_atTop 0)).mono fun i hi => (hx i hi).1,?_⟩
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨j,hj⟩ := (TopologicalSpace.denseRange_denseSeq (Set.Icc lo hi)).exists_dist_lt
    ⟨b,Set.Ioo_subset_Icc_self hb⟩ hε
  filter_upwards [hp.eventually (eventually_gt_atTop j)] with i hi
  rw [Function.comp_apply, dist_comm]
  exact ((hx i (Nat.zero_le j |>.trans_lt hi)).2 j hi).trans_lt hj

lemma valid_window {α lo hi C : ℝ} (w : Window α lo hi) (hc : 0 < C) :
    (⟨C,0,lo,hi⟩ : HodgeBounds.Format).Valid α := by
  obtain ⟨x,y⟩ := max_lt_iff.mp w.lower
  exact ⟨hc,x,w.open_lt.le,w.upper,by dsimp; linarith⟩

end AbsoluteHodge.Bridge.PP
