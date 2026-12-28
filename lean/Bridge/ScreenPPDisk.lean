module
public import Bridge.ScreenPPPre

/-! Products of specializing disks and uniform control from equality in the
ultralimit. The witnesses may depend on the sequence of turns. -/
@[expose] public noncomputable section

namespace AbsoluteHodge.Bridge.PP
open OAI.NumberTheory.Transcendence.PeriodBounds
open OAI.NumberTheory.Transcendence.Schanuel.MovingFlags OAI.NumberTheory.Transcendence.Schanuel.CAT
open HodgeBounds SchwarzBounds DigitWindows LimitStates Filter _root_.Topology
open scoped Alphabet
open OAI.NumberTheory.Transcendence.Schanuel.Circuit Arena

variable [Digit] [Arena.Facts] {S : Scale ℕ} {k : LogScale S.U}
    {J : Type} {I : J → Type} [∀ j, Finite (I j)] {R : ℕ → J → ℕ → Type}
    {Γ : Type 2} {L : Lineup S k I R Γ}
    {X : ℕ → Type} [∀ i, Alphabet (X i)] [∀ i, AddCommGroup (X i)] [S.Narrow X]

omit [Digit] [Arena.Facts] in
lemma uniform {U : Ultrafilter ℕ} {D : Type} [Nonempty D] (P Q : ℕ → D → Prop)
    (ok : ∀ f : ℕ → D, (∀ᶠ i in U, P i (f i)) → ∀ᶠ i in U, Q i (f i)) :
    ∀ᶠ i in U, ∀ d, P i d → Q i d := by
  classical
  by_contra h
  have bad : ∀ᶠ i in U, ∃ d, P i d ∧ ¬ Q i d := by
    rw [← Ultrafilter.frequently_iff_eventually]
    unfold Filter.Frequently
    simpa using h
  let f i := Classical.epsilon fun d => P i d ∧ ¬ Q i d
  have ex : ∀ᶠ i in U, P i (f i) ∧ ¬ Q i (f i) :=
    bad.mono fun _ bi => Classical.epsilon_spec bi
  exact (ex.and (ok f (ex.mono fun _ e => e.1))).exists.elim fun _ e => e.1.2 e.2

omit [S.Narrow X] in
lemma close {B : Batch ℕ} {a : Obj B X} {x y : Raw B X}
    {h : LogScale B.U} (tr : B.Trace h) (hx : x.Shows a) (hy : y.Shows a)
    {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ i in B.U, dist (x i) (y i) ≤ ε * Real.sqrt (Real.log (h.height i)) := by
  have ez := (hx.tie hy).sq_zero hx.live.bounded hy.live.bounded
  have hh := (B.toScale.eval_eq_zero_iff.mp ez).eventually_lt_const (pow_pos he 2)
  filter_upwards [hh] with i hi
  have hp := Real.log_pos (one_lt_two.trans_le (tr.large i))
  rw [tr.weight, inv_mul_eq_div, div_lt_iff₀ hp] at hi
  exact le_of_sq_le_sq (by rw [mul_pow,Real.sq_sqrt hp.le]; exact hi.le)
    (mul_nonneg he.le (Real.sqrt_nonneg _))

-- Adapted from OpenAI/math, PeriodBounds/DigitWindows/DiskProducts.lean.
omit [Arena.Facts] in
lemma wholo_pi {T : Type} [fi : Finite T] {U : T → Type} {A : Arena}
    {u : ∀ j, ℂ → A (U j)} {D : Set ℂ} (h : ∀ j, WHolo (u j) D) :
    WHolo (fun z => packPi (fun j => u j z)) D := by
  induction T, fi using nary_induction_fin with
  | empty =>
    simp only [packPi_empty]
    exact WHolo.const ..
  | peel _ i ih =>
    simp_rw [fun z => packPi_splitAt (fun j => u j z) i]
    exact ((h i).map₂ (ih (fun j => h _)) PreservesInterpolation.wMap_pack).map (PreservesInterpolation.wMap_run _)

lemma after_pi (tr : S.Trace k)
    {T : Type} [Finite T] {U : T → ℕ → Type}
    [∀ j i, Alphabet (U j i)] [∀ j i, AddCommGroup (U j i)] [∀ j, S.Narrow (U j)]
    {b : ∀ j g, (L.C g).Obj (U j)} (hb : ∀ j, L.After (U j) (b j)) :
    L.After (fun i => ∀ j, U j i) (fun g => (L.C g).packPi fun j => b j g) := by
  choose a ha Y using hb
  refine ⟨_,PP.packPi ha,?_⟩
  intro g
  choose c hc y hol cap circle center using fun j => Y j g
  obtain ⟨d, hd⟩ := (Set.finite_range c).bddAbove
  refine ⟨max 1 d, zero_lt_one.trans_le (le_max_left ..), fun i z => packPi fun j => y j i z,
    fun i => wholo_pi (fun j => hol j i), fun i z hz => Caps.packPi L.win.le (fun j => cap j i z hz),
    fun τ => Raw.Shows.packPi fun j => circle j τ, ?_⟩
  intro s hs
  refine Raw.Shows.packPi fun j => center j s (hs.mono ?_)
  intro i hi
  exact hi.trans (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right
    (neg_le_neg ((hd (Set.mem_range_self j)).trans (le_max_right ..))) (le_trans (by norm_num) (tr.large i))))

end AbsoluteHodge.Bridge.PP
