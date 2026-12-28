module
public import Bridge.K1GateBounds

/-! Uniform budgets for the selected family of coverings. All estimates
use the same eventual threshold on the overhead N, with level allowed
to grow as the logarithm of the height. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.K1
open OAI.NumberTheory.Transcendence PeriodBounds HodgeBounds CompositeHeights
open Schanuel.MovingFlags Real Arith Filter Asymptotics
variable [Digit] {V : Chapel} {I ι : Type} {u : Ultrafilter ι} {a : ι → Hour V I}
    {k : LogScale u} {B : ι → ℝ} {fixed : FixedList}

omit [Digit] in
private lemma eventually_afford {f : ι → ℝ} (h : f =O[↑u] B) (hb : ∀ᶠ i in u, 1 ≤ B i) :
    ∀ᶠ N : ℕ in atTop, ∀ᶠ i in u, f i ≤ N * B i := by
  obtain ⟨c,_,hc⟩ := h.exists_pos
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop c)] with N hN
  filter_upwards [hc.bound,hb] with i hi bi
  rw [Real.norm_of_nonneg (zero_le_one.trans bi)] at hi
  exact (le_abs_self _).trans (hi.trans (mul_le_mul_of_nonneg_right hN (zero_le_one.trans bi)))

private lemma sum_height (h : ControlledRate k a B) (T : Finset V.A) :
    (fun i => ∑ x ∈ T, height ((a i).b x)) =O[↑u] B := by
  classical
  induction T using Finset.induction_on with
  | empty => exact isBigO_of_le _ fun i => by simp
  | @insert y T hy ih =>
    simp only [Finset.sum_insert hy]
    exact (h.cost y).add ih

omit [Digit] in
private lemma band_height (k : LogScale u) (D : ℕ) :
    (fun i => (bandLimit (k.height i) D : ℝ)) =O[↑u] (fun i => Real.log (k.height i)) := by
  apply IsBigO.of_bound D
  filter_upwards [k.log.grows.eventually (eventually_ge_atTop 0)] with i hi
  change 0 ≤ Real.log (k.height i) at hi
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _),Real.norm_of_nonneg hi]
  exact Nat.floor_le (mul_nonneg (Nat.cast_nonneg _) hi)

private lemma band_plus (h : ControlledRate k a B) (D : ℕ) :
    (fun i => 1 + (bandLimit (k.height i) D : ℝ)) =O[↑u] B := by
  have one : (fun _ => (1:ℝ)) =O[↑u] B := by
    apply IsBigO.of_bound 1
    filter_upwards [h.low] with i hi
    simpa [Real.norm_of_nonneg (zero_le_one.trans hi)]
  exact one.add ((band_height k D).trans h.log)

private lemma stage_height (h : ControlledRate k a B) (D : ℕ) (T : Finset V.A) :
    (fun i => fund (a i) (bandLimit (k.height i) D) T) =O[↑u] B := by
  simpa only [fund,add_right_comm (1 : ℝ) (∑ _ ∈ _, _)] using
    ((band_plus h D).add (sum_height h T)).add h.arcs

private lemma fixed_bills (h : JointRate k a B fixed) (D : ℕ) (R : Rates V) :
    ∀ᶠ N : ℕ in atTop, ∀ᶠ i in u, ∀ v ∈ fixed, (∀ j, (a i).u j = Polynomial.X) ∧
      R.localMax (a i) (bandLimit (k.height i) D) v ≤ N * B i := by
  by_cases hf : fixed.Nonempty
  · obtain ⟨b,hb⟩ := h.2 hf
    have ready : ∀ᶠ N : ℕ in atTop, ∀ v ∈ fixed, ∀ᶠ i in u,
        R.localCost v b * (1 + (bandLimit (k.height i) D : ℝ)) ≤ N * B i :=
      (eventually_all_finset fixed).mpr fun v _ =>
        eventually_afford ((band_plus h.1 D).const_mul_left (R.localCost v b)) h.1.low
    filter_upwards [ready] with N hN
    filter_upwards [hb,(eventually_all_finset fixed).mpr hN] with i hi hv
    intro v mem
    refine ⟨hi.2,le_trans ?_ (hv v mem)⟩
    unfold Rates.localMax
    rw [hi.1]
    apply mul_le_mul_of_nonneg_left _ (R.localCost_nonneg _ _)
    split <;> simp
  · simp [Finset.not_nonempty_iff_eq_empty.mp hf]

private lemma log_warp_budget (V : Chapel) (k : LogScale u) (D : ℕ) :
    ∀ᶠ N : ℕ in atTop, ∀ᶠ i in u,
      Real.log (bandRoot V (k.height i) D).val ≤ N * Real.log (k.height i) := by
  obtain ⟨c,hc,le⟩ := warp_size V
  have one : (fun _ => (1:ℝ)) =O[↑u] (fun i => log (k.height i)) := by
    apply IsBigO.of_bound 1
    filter_upwards [k.log.grows.eventually (eventually_ge_atTop 1)] with i hi
    change 1 ≤ log (k.height i) at hi
    simpa [Real.norm_of_nonneg (zero_le_one.trans hi)]
  refine (eventually_afford ((one.add (band_height k D)).const_mul_left c)
    (k.log.grows.eventually (eventually_ge_atTop 1))).mono fun N hn => ?_
  exact hn.mono fun i hi => (le _).trans hi

theorem uniform_accounts (k : LogScale u) (a : ι → Hour V I) (t : Tent V)
    {R : Rates V} {T : Finset V.A} {c : ℝ}
    (unit : t.rw ≤ 1) (radius : t.rs ≤ R.rs)
    (pay : ∀ᶠ i in u, ∀ (n : ℕ) (L : Roster V) (B : ℝ), L.Ok n → c * fund (a i) n T ≤ B →
      ∃ st, Pay (a i) n t.g.vertices (warp V n) L t.g.beats ((a i).watched t.g) t.rw R B st) :
    UniformRun k a t (fun t => Ledger R t) := by
  intro D B fixed joint
  have price := eventually_afford ((stage_height joint.1 D T).const_mul_left c) joint.1.low
  filter_upwards [price,log_warp_budget V k D,fixed_bills joint D R,
    eventually_ge_atTop (R.C * (1 + t.C)),
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (R.H * (1 + t.C)))] with
    N hN hn fixed_ok pole arch
  filter_upwards [hN,hn,fixed_ok,pay] with i paid degree localcost buy
  refine ⟨unit,degree,radius,pole,arch,localcost,?_⟩
  intro L hL e he
  subst e
  exact buy _ L _ hL paid

end AbsoluteHodge.Bridge.K1
