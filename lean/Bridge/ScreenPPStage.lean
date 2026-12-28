module
public import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.BidiskMarks

/-! Uniform analytic stages for both kinds of packet families. Polynomial tails
are bounded independently of degree, and the sheet motion uses one common disk. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.PP
open OAI.NumberTheory.Transcendence.PeriodBounds
open HodgeBounds Filter _root_.Topology MarkedSystems Puiseux Metric

variable [Digit] {V : Chapel} {I ι : Type} {L : Filter ι}
    {a : ι → Hour V I}

omit [Digit] in
lemma finite_geometric {r : ℝ} (hr : 0 ≤ r) (small : r ≤ 1/2) (n : ℕ) :
    ∑ i ∈ Finset.range n, r ^ i ≤ 2 := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [Finset.sum_range_succ']
    simp only [pow_succ,pow_zero,← Finset.sum_mul]
    linarith [mul_le_mul_of_nonneg_right ih hr]

omit [Digit] in
lemma arc_tail {R : Type} [Semiring R] (σ : R →+* ℂ) (p : Polynomial R)
    {C : ℝ} (hc : 0 < C) (bound : ∀ m, ‖σ (p.coeff m)‖ ≤ C ^ m)
    (m : ℕ) (w : ℂ) (small : C * ‖w‖ ≤ 1/2) :
    ‖p.eval₂ σ w - ∑ i ∈ Finset.range m, σ (p.coeff i) * w ^ i‖ ≤
      (C * ‖w‖)^m * 2 := by
  let n := p.natDegree + 1
  have deg : p.natDegree < m + n := by unfold n; omega
  rw [Polynomial.eval₂_eq_sum_range' σ deg,Finset.sum_range_add, add_sub_cancel_left]
  refine (norm_sum_le _ _).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (finite_geometric (by positivity) small n) (by positivity))
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ => by
    rw [norm_mul, norm_pow, ← pow_add, mul_pow]
    exact mul_le_mul_of_nonneg_right (bound _) (by positivity)

lemma in_pen {ah : Hour V I} {C : ℝ} (hc : 0 < C) (bd : ah.Bounded C) (ar : ah.Arithmetic)
    {i : I} (p : ah.Choice i) (j : V.J) {w : ℂ}
    (h₁ : C * ‖w‖ ≤ 1/2) (h₂ : C^2 * ‖w‖ ≤ 1/4) :
    ah.arg p j w ∈ pen (V.f j).C.cusp C w := by
  have h := arc_tail p.σ (ah.u j) hc (bd p j)
  constructor
  · simpa [Hour.arg,ar.zero,mul_comm,mul_assoc,mul_left_comm] using h 1 w h₁
  · intro cusp
    have r := h 2 w h₁
    simp only [Finset.sum_range_succ,Finset.range_zero,Finset.sum_empty,ar.zero,ar.first j cusp,
      map_zero,map_one,zero_mul,zero_add,pow_one,one_mul] at r
    exact r.trans (by nlinarith [mul_le_mul_of_nonneg_right h₂ (norm_nonneg w)])

structure TracksOn (S : Set V.T) (r : ℝ) (h : Hour V I) : Prop where
  zero {i} (p : h.Choice i) : h.place p 0 = (h.stop p).t
  lands {i} (p : h.Choice i) (s : ℂ) (hs : ‖s‖ < r) : h.place p s ∈ S
  cont {i} (p : h.Choice i) : ContinuousOn (h.place p) (ball 0 r)
  track {i} (p : h.Choice i) : ∃ g D, h.Track p g D r

lemma staged {S : Set V.T} {C r : ℝ} (hs : IsCompact S) (hc : 0 < C) (hr : 0 < r)
    (ar : ∀ᶠ i in L, (a i).Arithmetic) (bd : ∀ᶠ i in L, (a i).Bounded C)
    (tr : ∀ᶠ i in L, TracksOn S r (a i)) :
    ∃ m : Stage V, ∀ᶠ i in L, (a i).AdmissibleStage m := by
  have first : ∀ᶠ w in 𝓝 (0:ℂ), C * ‖w‖ ≤ 1/2 :=
    (show Continuous (fun w : ℂ => C * ‖w‖) by fun_prop).continuousAt.eventually
      (ge_mem_nhds (by simp))
  have second : ∀ᶠ w in 𝓝 (0:ℂ), C^2 * ‖w‖ ≤ 1/4 :=
    (show Continuous (fun w : ℂ => C^2 * ‖w‖) by fun_prop).continuousAt.eventually
      (ge_mem_nhds (by simp))
  have rooms := eventually_all.mpr (fun j => ((V.f j).centered_on hs).pen_room C)
  obtain ⟨R,hR,h⟩ := Metric.eventually_nhds_iff.mp (first.and (second.and rooms))
  simp only [dist_zero_right] at h
  let m : Stage V := ⟨S,C,C,r,R,hs,hc,hc,hr,hR,fun j w hw t ht z hz =>
    (ball_subset_ball (min_le_left ..)).trans ((h hw).2.2 j t ht z hz)⟩
  refine ⟨m,?_⟩
  filter_upwards [ar,bd,tr] with i ha hb ht
  exact ⟨ha,hb,ht.zero,ht.lands,ht.cont,ht.track,
    fun p j w hw => in_pen hc hb ha p j (h hw).1 (h hw).2.1⟩

lemma staged_hodge (h : HodgeSpread L a) :
    ∃ m : Stage V, ∀ᶠ i in L, (a i).AdmissibleStage m := by
  obtain ⟨S,hS,s⟩ := h.compact
  obtain ⟨C,hC,b⟩ := h.bounded
  apply staged hS hC zero_lt_one h.arithmetic b
  filter_upwards [s,h.solo] with n hs solo
  have still {i} (p : (a n).Choice i) : (a n).place p = fun _ => ((a n).stop p).t :=
    funext (h.flow _)
  refine ⟨fun p => congrFun (still p) 0,fun p s _ => (congrFun (still p) s).symm ▸ hs p,
    fun p => (still p).symm ▸ continuousOn_const,?_⟩
  intro i p
  refine ⟨fun _ => p.σ.comp (a n).b,{((a n).stop p).t},rfl,solo p,
    fun s _ => congrFun (still p) s,fun s _ => ?_,fun _ _ _ => analyticAt_const⟩
  rw [h.sheet]
  rfl

lemma staged_height (h : HeightSpread L a) :
    ∃ m : Stage V, ∀ᶠ i in L, (a i).AdmissibleStage m := by
  obtain ⟨t,g,⟨S,hS,compact⟩,_,walk,lands,U,hU,joint⟩ := h.chart
  have cont : ContinuousAt (Function.uncurry V.flow) (t,0) := (walk.2.self_of_nhds).1
  have inside : S ∩ U ∈ 𝓝 (Function.uncurry V.flow (t,0)) := by
    simpa only [Function.uncurry_apply_pair,walk.1] using inter_mem hS hU
  have regions := (cont.eventually (eventually_mem_set.mpr inside)).and walk.2
  unfold Filter.Eventually at regions
  rw [nhds_prod_eq,mem_prod_iff] at regions
  obtain ⟨T,hT,W,hW,all⟩ := regions
  obtain ⟨r,hr,subset⟩ := Metric.mem_nhds_iff.mp hW
  have bd : ∀ᶠ n in L, (a n).Bounded 1 :=
    h.straight.mono fun n hn => Hour.one_of_straight _ hn
  refine staged compact zero_lt_one hr h.arithmetic bd ?_
  filter_upwards [lands T hT,joint] with n hn hj
  have ok {i} (p : (a n).Choice i) (s : ℂ) (hs : ‖s‖ < r) :=
    all (show (((a n).stop p).t,s) ∈ T ×ˢ W from ⟨hn p,subset (mem_ball_zero_iff.mpr hs)⟩)
  refine ⟨fun _ => walk.1 _,fun p s hs => (ok p s hs).1.1,?_,?_⟩
  · intro i p s hs
    exact ((ok p s (mem_ball_zero_iff.mp hs)).2.1.comp
      (continuousAt_const.prodMk_nhds continuousAt_id)).continuousWithinAt
  intro i p
  refine ⟨g,U,(hj p).2.1,(hj p).2.2,fun s hs => (ok p s hs).1.2,
    fun s hs => (ok p s hs).2.2.1,?_⟩
  intro s hs x
  exact (ok p s hs).2.2.2 (fun _ => ((a n).stop p).t) id s rfl rfl continuousAt_const
    (fun _ => analyticAt_const) analyticAt_id x

omit [Digit] in
theorem haveStages : HaveStages := by
  intro _ V I ι L a h
  exact h.elim staged_hodge staged_height

end AbsoluteHodge.Bridge.PP
