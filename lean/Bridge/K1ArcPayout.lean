module
public import Bridge.K1Norm
public import Bridge.K1SlotRadial
public import Bridge.K1HeightServe

/-! Uniform clearance on the chosen arc and payout at all sampled slots.
The finite tests use a single filter scope for every choice of prices. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.K1
open OAI.NumberTheory.Transcendence PeriodBounds HodgeBounds FourierGates Filter Topology
open Schanuel.Circuit Schanuel.Presentation Schanuel.MovingFlags VolumeComparison
open HodgeBounds.DiagramBounds Seating Arena PP LimitStates
open MarkedSystems Puiseux Metric
open scoped Alphabet

attribute [local instance] OriginalSpaceLaws.holds FullBand.Core.holds Arena.Facts.holds
  StateSpace.CoreLaw.holds

variable [Digit] {V : Chapel} {I : Type} {a : ℕ → Hour V I} {U : Ultrafilter ℕ}
    {S : Scale ℕ} {k : LogScale S.U} {N : ℕ} {i : ℕ} {j : I}
    {free : (U : Filter ℕ) ≤ atTop} {big : ∀ i, 2 ≤ k.height i}
    {G : Choices a U → ∀ j, ChartGrid a k N j} {f : HodgeBounds.Format}
    {T : Tent V} {α hi ε : ℝ}

omit [Digit] in
lemma sector_clear {u c D : ℝ} (large : 1 ≤ u) (hD : c+1 ≤ D) :
    Real.exp (-D*u) ≤ Real.exp (-(c*u))/2 := by
  rw [le_div_iff₀' (by norm_num : (0:ℝ) < 2)]
  calc
    _ ≤ Real.exp 1 * Real.exp (-D*u) := mul_le_mul_of_nonneg_right
      (by linarith [Real.add_one_le_exp (1:ℝ)]) (Real.exp_pos _).le
    _ ≤ _ := by
      rw [←Real.exp_add,Real.exp_le_exp]
      nlinarith only [large,mul_le_mul_of_nonneg_right hD (zero_le_one.trans large)]

lemma arc_admits (u D : ℝ) (large : 1 ≤ u) (pos : 0 < f.C) (hD : f.C+1 ≤ D)
    (small : Real.exp (-(f.C*u)) < min T.m.r T.m.size)
    (stage : (a i).AdmissibleStage T.m) (active : Engagement T (a i))
    (p : (a i).Choice j) (b : V.J) (s : ℂ) (hs : ‖s‖ < T.rs) (φ : ℝ) :
    let y := (a i).perch p b s (q (sectorW (f.C*u) φ))
    (V.f b).P.base y ∈ T.m.S ∧ (V.f b).P.Admits D u y := by
  intro y
  let w := q (sectorW (f.C*u) φ)
  have hw : ‖w‖ = Real.exp (-(f.C*u)) := norm_sectorW _ _
  have hsm : ‖s‖ < T.m.size := hs.trans_le (T.rs_le.trans T.fit.sub)
  have wr : ‖w‖ < T.m.r := hw.trans_lt (lt_min_iff.mp small).1
  have w0 : w ≠ 0 := norm_ne_zero_iff.mp (hw.trans_ne (Real.exp_pos _).ne')
  have atp : (a i).At p b s w y := (a i).at_perch (stage.exists_at p b s w hsm wr w0)
  have hb : (V.f b).P.base y = (a i).place p s := congrArg Prod.fst atp
  have hz : (V.f b).P.z y = (a i).arg p b w := congrArg Prod.snd atp
  refine ⟨hb.symm ▸ stage.lands p s hsm,?_,?_⟩
  · rw [hz,Hour.arg,active.straight,Polynomial.eval₂_X,hw]
    exact (Real.exp_le_one_iff.mpr (neg_nonpos.mpr
      (mul_nonneg pos.le (zero_le_one.trans large)))).trans (by linarith)
  · rw [hb,hz]
    apply Set.Subset.trans _ (stage.clearance p b s w hsm wr)
    apply ball_subset_ball
    rw [hw]
    have le := sector_clear large hD
    exact le_min le (by linarith [(lt_min_iff.mp small).2,Real.exp_pos (-(f.C*u))])

local notation "t" => Therm.front

def ArcPaid (T : Tent V) (f : HodgeBounds.Format) (ε hi : ℝ) (E : ArchCharts V)
    (G : Choices a U → ∀ j, ChartGrid a k N j) (i : ℕ) (m : Choices a U) : Prop :=
  (a i).AdmissibleStage T.m → Engagement T (a i) →
  ∀ (j : I) (plan : Plan (a i).SectorChart f.N), plan.Fits (k.height i) →
    let v := (ChartGrid.devices E G hi m j).view
    ∀ s : ℂ, ‖s‖ < T.rs → ∀ φ : ℝ, ∀ z,
      SlotPayout (a := a) (i := i) t (v.motifs i) plan (v.pick i) (f.C * k.height i) s φ z
        (ε * Real.log (k.height i))

set_option maxHeartbeats 600000 in
theorem arc_paid [Finite I]
    (chosen : Digit.val = 2 ∨ Digit.val = 5) (trace : S.Trace k)
    (gr : Grids free big G) {E : ArchCharts V} (plays : ∀ j, (E j).Plays N)
    (v : f.Valid α) (hε : 0 < ε) (m : Choices a U) :
    ∀ᶠ i in S.U, ArcPaid T f ε hi E G i m := by
  let D := max (panelWidth V.RankI f.N) (f.C+1)
  have scores : ∀ᶠ i in S.U, ∀ j b, ∀ r : Region,
      width (Keys (V.RankI b) r) ≤ D * Real.log (k.height i) →
      ∀ x, (V.f b).P.base x ∈ T.m.S → (V.f b).P.Admits D (k.height i) x →
      Payout t ((E b).deposit (G m j).W i r x) (width (Keys (V.RankI b) (r.high 0)))
        (ε * Real.log (k.height i)) := by
    rw [eventually_all]
    intro j
    rw [eventually_all]
    intro b
    obtain ⟨s,hs,ev⟩ := survey_profile chosen trace gr E plays m j b T.m.compact D
    exact (ev ε hε).mono fun i h r hr x hx => h r hr x (subset_of_mem_nhdsSet hs hx)
  have grow := (Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp
    (k.grows.const_mul_atTop v.pos)))
  filter_upwards [scores,grow.eventually (gt_mem_nhds (lt_min T.m.good T.m.size_pos))]
    with i score small stage active j p fit view s hs φ z
  have hk : 1 < k.height i := one_lt_two.trans_le (big i)
  have good := arc_admits (k.height i) D hk.le v.pos (le_max_right ..) small stage active
    ((G m j).pick i) z.1 s hs φ
  exact score j z.1 (p.bin z).r ((panel_width (ι := V.RankI) hk fit z).trans
    (mul_le_mul_of_nonneg_right (le_max_left ..) (Real.log_pos hk).le)) _ good.1 good.2

def radial_scope [Finite I]
    (chosen : Digit.val = 2 ∨ Digit.val = 5) (trace : S.Trace k)
    (gr : Grids free big G) (E : ArchCharts V) (plays : ∀ j, (E j).Plays N)
    (T : Tent V) (hi : ℝ) (v : f.Valid α) (hε : 0 < ε) :
    Post.Scope S.U (Choices a U) where
  good := ArcPaid T f ε hi E G
  often := arc_paid chosen trace gr plays v hε

end AbsoluteHodge.Bridge.K1
