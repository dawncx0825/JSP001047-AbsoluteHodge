module
public import Bridge.HodgeProfile
public import Bridge.HodgeGrid
public import Bridge.K1ArcPayout
public import Bridge.ScreenPPStage

/-! Clearance and the actual diagonal profile along a straight cusp arc. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.K1
open OAI.NumberTheory.Transcendence PeriodBounds HodgeBounds
open LimitStates Filter Schanuel.MovingFlags PP SchwarzBounds
open MarkedSystems Puiseux FlagInterpolation Metric Topology Arena
attribute [local instance] OriginalSpaceLaws.holds FullBand.Core.holds Arena.Facts.holds
  StateSpace.CoreLaw.holds
variable [Digit] {V : Chapel} {Z : Type} {a : ℕ → Hour V Z} {U : Ultrafilter ℕ}
    {S : Scale ℕ} {K : LogScale S.U} {N : ℕ} {hi C : ℝ}
    {free : (U : Filter ℕ) ≤ atTop} {big : ∀ i, 2 ≤ K.height i}
    {G : Choices a U → ∀ j, ChartGrid a K N j}

theorem straight_clear (h : HeightSpread S.U a) (hc : 0 < C)
    {z : Z} (p : ∀ i, (a i).Choice z) (j : V.J) (θ : ℕ → ℝ) (x : ℕ → (V.f j).P.Y)
    (loc : ∀ᶠ i in S.U, (a i).At (p i) j 0 (q (sectorW (C*K.height i) (θ i))) (x i)) :
    ∃ s : Set V.T, IsCompact s ∧
      Tendsto (fun i => (V.f j).P.base (x i)) S.U (𝓝ˢ s) ∧
      ∀ᶠ i in S.U, (V.f j).P.Admits (C+1) (K.height i) (x i) := by
  obtain ⟨m,st⟩ := staged_height h
  have grow := Real.tendsto_exp_neg_atTop_nhds_zero.comp (K.grows.const_mul_atTop hc)
  have hsm : ‖(0:ℂ)‖ < m.size := by simpa using m.size_pos
  refine ⟨m.S,m.compact,?_,?_⟩
  · intro s hs
    change ∀ᶠ i in S.U, (V.f j).P.base (x i) ∈ s
    filter_upwards [loc,st] with i atp stage
    have hb : (V.f j).P.base (x i) = (a i).place (p i) 0 := congrArg Prod.fst atp
    rw [hb]
    exact subset_of_mem_nhdsSet hs (stage.lands (p i) 0 hsm)
  filter_upwards [loc,st,h.straight,K.grows.eventually (eventually_ge_atTop 1),
    grow.eventually (gt_mem_nhds (lt_min m.good m.size_pos))] with i atp stage straight large small
  let w := q (sectorW (C*K.height i) (θ i))
  have hw : ‖w‖ = Real.exp (-(C*K.height i)) := norm_sectorW _ _
  have wr : ‖w‖ < m.r := hw.trans_lt (lt_min_iff.mp small).1
  have hb : (V.f j).P.base (x i) = (a i).place (p i) 0 := congrArg Prod.fst atp
  have hz : (V.f j).P.z (x i) = (a i).arg (p i) j w := congrArg Prod.snd atp
  constructor
  · rw [hz,Hour.arg,straight,Polynomial.eval₂_X,hw]
    exact (Real.exp_le_one_iff.mpr (neg_nonpos.mpr
      (mul_nonneg hc.le (zero_le_one.trans large)))).trans (by linarith)
  · rw [hb,hz]
    apply Set.Subset.trans _ (stage.clearance (p i) j 0 w hsm wr)
    apply ball_subset_ball
    rw [hw]
    have le := sector_clear (c := C) large (le_refl (C+1))
    change Real.exp (-(C*K.height i)) < min m.r m.size at small
    exact le_min le (by linarith [(lt_min_iff.mp small).2,Real.exp_pos (-(C*K.height i))])

set_option maxHeartbeats 1300000 in
theorem straight_standard (chosen : Digit.val = 2 ∨ Digit.val = 5) (tr : S.Trace K)
    (gr : Grids free big G) (E : ArchCharts V) (plays : ∀ j, (E j).Plays N)
    (m : Choices a U) (z : Z) (j : V.J) (h : HeightSpread S.U a) (hc : 0 < C)
    (θ : ℕ → ℝ) (x : ℕ → (V.f j).P.Y)
    (loc : ∀ᶠ i in S.U, (a i).At ((G m z).pick i) j 0 (q (sectorW (C*K.height i) (θ i))) (x i))
    (wt : V.RankI j → ℤ) (temp : Tempered (S := S) K wt ((E j).B ∘ x) ((E j).F ∘ x))
    {β : ℝ} (inside : β ∈ Set.Ioo (0:ℝ) 1) (safe : β ∉ ((G m z).device E hi).bad) :
    let t := ((G m z).device E hi).tint inside safe
    Standard (t.L.state (.one wt (fuse S.U ((E j).F ∘ x)))) := by
  intro t
  obtain ⟨s,hs,base,adm⟩ := straight_clear h hc (G m z).pick j θ x loc
  have shown := (cp_good (B := ⟨S,(G m z).arch⟩) (plays j) (G m z).grid.toCore x).shows
  have std := standard_grid chosen tr gr E plays m z j hs base adm shown
  have equal {R : ℕ → Region} {l u : ℝ} (box : S.Box R l u) :
      (t.L.state (.one wt (fuse S.U ((E j).F ∘ x)))).onBand R =
        (BandFamily.obj (B := t.B) (fun i => (E j).cp t.W i (x i))).onBand R := by
    let _ : S.Brief R := box.narrow_word
    exact (normalized t (plays j) (G m z).grid.toCore x wt
      (fun d g hg => temp d g (.of_forall hg)) R).unique
        (shown.restrict (fun i => (R i).all _)) rfl
  exact ⟨fun box le => (equal box).trans (std.cold box le),
    fun box le => (equal box).trans (std.hot box le)⟩

#print axioms straight_standard
end AbsoluteHodge.Bridge.K1
