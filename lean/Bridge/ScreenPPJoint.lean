module
public import Bridge.ScreenPPQuiet

/-! Diagonal selection of packet data for countably many shelves from finite
choices. The height gap absorbs the full logarithmic prefix in the loss estimate. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.PP
open OAI.NumberTheory.Transcendence.PeriodBounds
open OAI.NumberTheory.Transcendence.Schanuel.MovingFlags
open HodgeBounds SchwarzBounds DigitWindows LimitStates Filter _root_.Topology

lemma choose_joint {ι : Type} {κ : Type} [Countable κ] {L : Filter ι}
    {O : ι → Type*} [∀ i, Nonempty (O i)] {k : ι → ℕ} (hk : Tendsto k L atTop)
    {P : ∀ i, O i → κ → ℕ → Prop}
    (finite : ∀ F : Set κ, F.Finite → ∀ m : ℕ, 0 < m →
      ∀ᶠ i in L, ∃ o : O i, ∀ c ∈ F, P i o c m) :
    ∃ (o : ∀ i, O i) (p : ι → ℕ), Tendsto p L atTop ∧
      ∀ c, ∀ᶠ i in L, P i (o i) c (p i) := by
  classical
  obtain ⟨e,he⟩ := Countable.exists_injective_nat κ
  let A i n := ∃ o : O i, ∀ c, e c < n → P i o c n
  let p i := Nat.findGreatest (A i) (k i)
  have feasible (i) : A i (p i) :=
    Nat.findGreatest_spec (P := A i) (Nat.zero_le _)
      ⟨Classical.arbitrary _,fun _ h => (Nat.not_lt_zero _ h).elim⟩
  have hp : Tendsto p L atTop := by
    refine tendsto_atTop.2 fun n => ?_
    have fin : Set.Finite {c | e c < n + 1} := (Set.finite_Iio _).preimage he.injOn
    filter_upwards [finite _ fin _ (Nat.succ_pos n),hk.eventually (eventually_ge_atTop (n+1))]
      with i ho hi
    exact (Nat.le_succ n).trans (Nat.le_findGreatest (P := A i) hi ho)
  choose o good using feasible
  exact ⟨o,p,hp, fun c => (hp.eventually (eventually_gt_atTop (e c))).mono
    fun i hi => good i c hi⟩

variable [Digit] [FullBand.Core] [StateSpace.CoreLaw]
    {V : Chapel} {I : Type} {a : ℕ → Hour V I} {u : Ultrafilter ℕ}
    {k : LogScale u} {t : Therm} {α : ℝ} {O : ℕ → Type*} [∀ i, Nonempty (O i)]
    {seen : (∀ i, O i) → EvaluationWindow a → Prop}

abbrev Row (a : ℕ → Hour V I) (i : ℕ) := Diagram V.RankI (a i).SectorChart

theorem edged_of_finite (big : ∀ i, 2 ≤ k.height i) (ht : 0 ≤ t.width)
    (good : ∀ o v, seen o v → Profiled k t v)
    (test : ∀ i, O i → HodgeBounds.Format → Row a i → ℕ → Prop)
    (finite : ∀ {κ : Type} [Finite κ] (s : κ → Collection a),
      (∀ c, (s c).Valid u k.height α) → ∀ m : ℕ, 0 < m →
      ∀ᶠ i in u, ∃ o : O i, ∀ c, ∀ n < tally k.height (s c) i,
        test i o (s c).fmt ((s c).row n i) m)
    (center : ∀ o v w, seen o v → seen o w → ∀ (f : HodgeBounds.Format), f.Valid α →
      ∀ (d : ∀ i, Row a i), (∀ᶠ i in u, (d i).Fits f (k.height i)) →
      ∀ p : ℕ → ℕ, Tendsto p u atTop → (∀ᶠ i in u, test i (o i) f (d i) (p i)) →
      Compared u t.width k.height d (v.sings t k.height f.C) (w.sings t k.height f.C)) :
    Edged k t α seen := by
  intro κ _ s hs
  let P i (o : O i) c m := ∀ n < tally k.height (s c) i, test i o (s c).fmt ((s c).row n i) m
  have small : ∀ F : Set κ, F.Finite → ∀ m : ℕ, 0 < m →
      ∀ᶠ i in u, ∃ o : O i, ∀ c ∈ F, P i o c m := by
    intro F hF m hm
    let := hF.fintype
    filter_upwards [finite (fun c : F => s c) (fun c => hs c) m hm] with i hi
    obtain ⟨o,ho⟩ := hi
    exact ⟨o,fun c hc => ho ⟨c,hc⟩⟩
  obtain ⟨o,p,hp,h⟩ := choose_joint (tendsto_nat_floor_atTop.comp k.log.grows) small
  refine ⟨o,?_⟩
  intro c v w hv hw
  refine match_of_compared big ht _ (good o v hv) (good o w hw) ?_
  intro d hd
  have localTests : ∀ᶠ i in u, (d i).Fits (s c).fmt (k.height i) ∧
      test i (o i) (s c).fmt (d i) (p i) := by
    filter_upwards [hd,h c] with i hi hi'
    obtain ⟨n,hn,e⟩ := hi
    rw [e]
    exact ⟨tally_fits _ _ i n hn, hi' n hn⟩
  exact center o v w hv hw _ (hs c).fmt d (localTests.mono fun _ hi => hi.1) p hp
    (localTests.mono fun _ hi => hi.2)

def loss (k : LogScale u) (α : ℝ) (s : Collection a) (i : ℕ) : ℝ :=
  (tally k.height s i : ℝ) * (k.height i ^ (1 + α - 2 * s.fmt.βlo))

omit [FullBand.Core] [StateSpace.CoreLaw] in
lemma loss_zero {s : Collection a} (valid : s.fmt.Valid α) :
    Tendsto (loss k α s) u (𝓝 0) := by
  let r := 2 * s.fmt.βlo - (1 + α)
  have hr : 0 < r := sub_pos.mpr valid.gap
  have h := (isLittleO_log_rpow_atTop hr).tendsto_div_nhds_zero.comp k.grows
  have big := k.grows.eventually (eventually_gt_atTop 1)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h ?_ ?_
  · filter_upwards [big] with i hi
    have hk := zero_lt_one.trans hi
    dsimp only [loss]
    positivity
  filter_upwards [big] with i hi
  have he : 1 + α - 2 * s.fmt.βlo = -r := by unfold r; ring
  dsimp only [loss, Function.comp_apply]
  rw [he,Real.rpow_neg (zero_le_one.trans hi.le),div_eq_mul_inv]
  exact mul_le_mul_of_nonneg_right ((Nat.cast_le.mpr (tally_le _ _ i)).trans
    (Nat.floor_le (Real.log_nonneg hi.le))) (inv_nonneg.mpr (Real.rpow_nonneg (zero_le_one.trans hi.le) _))

omit [FullBand.Core] [StateSpace.CoreLaw] in
lemma finite_loss {κ : Type} [Fintype κ] (s : κ → Collection a)
    (valid : ∀ c, (s c).fmt.Valid α) (C : κ → ℝ) {b : ℝ} (pos : 0 < b) :
    ∀ᶠ i in u, (∑ c, C c * loss k α (s c) i) < b := by
  have lim : Tendsto (fun i => ∑ c, C c * loss k α (s c) i) u (𝓝 (∑ _ : κ, (0:ℝ))) :=
    tendsto_finsetSum _ (fun c _ => by simpa using
      ((loss_zero (k := k) (valid c)).const_mul (C c)))
  simp only [Finset.sum_const_zero] at lim
  exact lim.eventually_lt_const pos

end AbsoluteHodge.Bridge.PP
