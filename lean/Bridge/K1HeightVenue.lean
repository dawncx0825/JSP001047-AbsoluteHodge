module
public import Bridge.K1HeightRoute
public import Bridge.ScreenPPStage

/-! Build a normalized tent from height spread alone. Use the common
radius and straight arcs, so every embedding is an actor. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.K1
open OAI.NumberTheory.Transcendence PeriodBounds HodgeBounds CompositeHeights
open Schanuel.MovingFlags Filter Topology Asymptotics

variable [Digit] {V : Chapel} {I ι : Type} {u : Ultrafilter ι}
    {a : ι → Hour V I} {k : LogScale u} {α : ℝ}

def allowance (k : LogScale u) (a : ι → Hour V I) (α : ℝ) (i : ι) : ℝ :=
  (k.height i) ^ α * (a i).leaf.δ

lemma height_rate (h : HeightSpread ↑u a) (pace : CoordinateGrowth k a α) :
    JointRate k a (allowance k a α) ∅ := by
  obtain ⟨c,pos,price⟩ := pace.log.exists_pos
  have low : ∀ᶠ i in u, 1 ≤ allowance k a α i := by
    filter_upwards [price.bound,k.grows.eventually (eventually_ge_atTop 1),
      k.log.grows.eventually (eventually_ge_atTop c)] with i hi hk hcost
    change c ≤ Real.log (k.height i) at hcost
    have h0 := (a i).leaf.pos
    have hk' : 0 < k.height i := zero_lt_one.trans_le hk
    change ‖Real.log (k.height i)‖ ≤ c * ‖allowance k a α i‖ at hi
    rw [Real.norm_of_nonneg (show 0 ≤ allowance k a α i by unfold allowance; positivity)] at hi
    apply (mul_le_mul_iff_right₀ pos).mp
    rw [mul_one]
    exact hcost.trans ((le_abs_self _).trans hi)
  refine ⟨⟨pace,low,?_⟩,fun hempty => (Finset.not_nonempty_empty hempty).elim⟩
  let R := ‖arcCost (fun _ : V.J => (Polynomial.X : Polynomial qbar))‖
  apply IsBigO.of_bound R
  filter_upwards [h.straight,low] with i hi hi'
  rw [show (a i).u = fun _ => Polynomial.X from funext hi]
  exact le_mul_of_one_le_right (norm_nonneg _)
    (hi'.trans (le_abs_self _))

lemma anchored_zero {m : Stage V} {a : Hour V I} (h : a.AdmissibleStage m) :
    a.Anchored m 0 := by
  refine ⟨h,?_⟩
  intro i p
  obtain ⟨g,U,track⟩ := h.track p
  exact ⟨g,U,track,fun _ _ _ => map_zero _⟩

structure Engagement (t : Tent V) (a : Hour V I) : Prop where
  tuned (i) (p : a.Choice i) : a.TunedIn p t.g
  acts (i) (p : a.Choice i) : a.Acts p t.g
  straight (j) : a.u j = Polynomial.X

theorem height_venue [T2Space V.T] [Finite I] [Nonempty I]
    (h : HeightSpread ↑u a) (pace : CoordinateGrowth k a α) :
    ∃ t : Tent V, t.g.Minted ∧ t.normalize = true ∧
    (∀ᶠ n in u, Engagement t (a n)) ∧
    ∀ D, ∀ᶠ M in atTop, ∀ᶠ n in u,
      Service t (a n) (k.height n) D M (allowance k a α n) ∅ := by
  obtain ⟨m,adm⟩ := PP.staged_height h
  have ctrl : ControlledChoices a u m true := ⟨by simp,fun _ => h,adm⟩
  have pos : ∀ᶠ x in 𝓝[>] (0:ℝ), 0 < x := self_mem_nhdsWithin
  have limit (x : ℝ) (hx : 0 < x) : ∀ᶠ y in 𝓝[>] (0:ℝ), y < x :=
    mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hx)
  obtain ⟨w,hw,small,run⟩ := (pos.and
    ((limit _ (lt_min m.good zero_lt_one)).and (venue k a m ctrl))).exists
  have w1 : w < 1 := lt_of_lt_of_le small (min_le_right ..)
  have wr : w < m.r := lt_of_lt_of_le small (min_le_left ..)
  have cp : 0 < w / 3 := by positivity
  obtain ⟨g,hg,hc,fit,minted,plays⟩ := height_routes h 0 m adm (w / 3 : ℝ)
    (by exact_mod_cast cp.ne') (by rw [Complex.norm_real,Real.norm_of_nonneg cp.le]; linarith)
  have place : ∀ᶠ n in u, (a n).Anchored m g.O ∧ (a n).Interested g := by
    filter_upwards [adm,plays] with n hn all
    let i := Classical.arbitrary I
    let p := Classical.arbitrary ((a n).Choice i)
    exact ⟨hg.symm ▸ anchored_zero hn,i,p,(all i p).1⟩
  obtain ⟨C,start⟩ := (run g fit place).exists
  obtain ⟨s,hs,r,book⟩ := (pos.and ((limit _ g.good).and start)).exists
  let t : Tent V := ⟨m,g,w/3,w/2,w,s,fit,cp,by linarith,by linarith,hc,
    by linarith,wr.le,hs,r.le,C,true⟩
  exact ⟨t,minted,rfl,(plays.and h.straight).mono fun n hn =>
    ⟨fun i p => (hn.1 i p).1,fun i p => (hn.1 i p).2,hn.2⟩,
    fun D => book t rfl rfl rfl rfl rfl rfl D _ ∅ (height_rate h pace)⟩

end AbsoluteHodge.Bridge.K1

