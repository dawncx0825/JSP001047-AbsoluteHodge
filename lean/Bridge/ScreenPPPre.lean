module
public import OAI.NumberTheory.Transcendence.PeriodBounds.LimitStates.SquaredDistance
public import OAI.NumberTheory.Transcendence.PeriodBounds.Entropy.Center
public import OAI.NumberTheory.Transcendence.PeriodBounds.SchwarzBounds.PositiveFormulas
public import OAI.NumberTheory.Transcendence.PeriodBounds.SchwarzBounds.FormulaTranslation
public import OAI.NumberTheory.Transcendence.Schanuel.CAT.Disk

/-! A finite positive primitive expression on the sampling circle gives a
single product of arithmetic sources, with uniform bounds on all input sizes. -/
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

omit [Digit] [∀ i, Alphabet (X i)] [Arena.Facts] [∀ i, AddCommGroup (X i)] in
lemma width_bound (tr : S.Trace k) : ∃ d : ℕ, ∀ᶠ i in S.U, width (X i) ≤ d * Real.log (k.height i) := by
  obtain ⟨c,h⟩ := OAI.Analysis.Scale.Narrow.bounded (S := S) (X := X)
  obtain ⟨n,hn⟩ := exists_nat_gt c
  refine ⟨n,h.mono ?_⟩
  intro i hi
  rw [tr.weight, inv_mul_eq_div] at hi
  exact (div_le_iff₀ (Real.log_pos (one_lt_two.trans_le (tr.large i)))).mp (hi.trans hn.le)

lemma pre_feed (tr : S.Trace k)
    {a : ∀ p, (L.turning p).Obj X} (h : L.Before X a) :
    ∃ (z : ∀ i, Feed I (R i) (X i)) (d : ℕ),
      (∀ᶠ i in S.U, (z i).Fits d (k.height i)) ∧
      ∀ p : Sigma L.Turn, Raw.Shows (B := L.B p.1)
        (fun i => (L.arena p.1 i).shift
          ((z i).emit L.t.width (L.song p.1 i (p.2.s i) (p.2.θ i))) L.t.l) (a p).val := by
  cases h with
  | @cold X _ _ _ h =>
    refine ⟨fun _ => .anchor false,0,Eventually.of_forall fun _ => trivial,?_⟩
    intro p
    simp only [Feed.emit, Bool.false_eq_true, ite_false, Arena.shift_anchor, zero_add]
    exact Raw.shows_anchor (L.B p.1) X L.t.l
  | @hot X _ _ _ h =>
    refine ⟨fun _ => .anchor true,0,Eventually.of_forall fun _ => trivial,?_⟩
    intro p
    simp only [Feed.emit, ite_true, Arena.shift_anchor, Therm.width, sub_add_cancel]
    exact Raw.shows_anchor (L.B p.1) X L.t.u
  | @seed j r _ x a h =>
    obtain ⟨c,hc⟩ := width_bound (X := fun i => Word (r i)) tr
    obtain ⟨d,hd⟩ := exists_nat_gt ((c:ℝ) / Real.log Digit.val)
    refine ⟨fun i => .seed j (r i) (x i) (AddEquiv.refl _), d, hc.mono ?_, ?_⟩
    · intro i hi
      change ((r i).len : ℝ) ≤ d * Real.log (k.height i)
      simp only [Word, DigitRing.width_eq] at hi
      have hp := Real.log_pos (one_lt_two.trans_le (tr.large i))
      apply le_of_mul_le_mul_right _ Digit.log_base_pos
      exact hi.trans (by rw [mul_right_comm]; exact mul_le_mul_of_nonneg_right ((div_lt_iff₀ Digit.log_base_pos).mp hd).le hp.le)
    · intro p
      have re {A : Arena} {Z : Type} [AddCommGroup Z] (u : A Z) : run (AddEquiv.refl Z).toEquiv u = u := by
        exact run_id _
      simp only [Feed.emit, re]
      exact h p

lemma pre_sample (tr : S.Trace k)
    {a : ∀ p, (L.turning p).Obj X} (h : L.Pre a) :
    ∃ (P : ∀ i, SampleProduct I (R i) (X i)) (d : ℕ),
      (∀ᶠ i in S.U, (P i).src.Fits d (k.height i)) ∧
      ∀ p : Sigma L.Turn, Raw.Shows (B := L.B p.1)
        (fun i => (L.arena p.1 i).shift
          ((P i).sample L.t.width (L.song p.1 i (p.2.s i) (p.2.θ i))) L.t.l) (a p).val := by
  obtain ⟨T, Y, b, hb, m, hm⟩ := h
  choose z d hd hz using fun t => pre_feed tr (hb t)
  choose r hr using fun t => width_bound (X := Y t) tr
  have few (t : T) : Few S (Y t) := by
    have f {U : ℕ → Type} [∀ i, Alphabet (U i)] [∀ i, AddCommGroup (U i)] [S.Narrow U]
        {a : ∀ p, (L.turning p).Obj U} (hx : L.Before U a) : Few S U := by
      cases hx with
      | cold h | hot h => exact h
      | seed => exact Few.tag ..
    exact f (hb t)
  choose q hq using few
  obtain ⟨D,hD⟩ := (Set.finite_range d).bddAbove
  obtain ⟨R',hR⟩ := (Set.finite_range r).bddAbove
  obtain ⟨Q,hQ⟩ := (Set.finite_range q).bddAbove
  let P : ∀ i, SampleProduct I (R i) (X i) := fun i =>
    ⟨⟨T, fun t => Y t i, fun t => z t i⟩, m i⟩
  let N := max (max D R') (max Q (Nat.card T))
  refine ⟨P,N,?_,?_⟩
  · filter_upwards [eventually_all.mpr hd,eventually_all.mpr hr,eventually_all.mpr hq] with i hi hi' hi''
    have lk := (Real.log_pos (one_lt_two.trans_le (tr.large i))).le
    refine ⟨⟨show Nat.card T ≤ N by unfold N; omega,?_,?_⟩,?_⟩
    · intro t
      exact (hi' t).trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr
        ((hR (Set.mem_range_self t)).trans (show R' ≤ N by unfold N; omega))) lk)
    · intro t
      change (z t i).Fits N (k.height i)
      have ht := hi t
      generalize z t i = w at *
      cases w with
      | anchor => trivial
      | seed => exact ht.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr
          ((hD (Set.mem_range_self t)).trans (show D ≤ N by unfold N; omega))) lk)
    · intro t
      exact (hi'' t).trans ((hQ (Set.mem_range_self t)).trans (show Q ≤ N by unfold N; omega))
  · intro p
    rw [hm]
    simp only [P, SampleProduct.sample, Sources.emit, Pattern.eval, ← Arena.gradeQ_shift,
      ← Arena.gradeK_shift, Arena.shift_packPi]
    exact ((Raw.Shows.packPi fun t => hz t p).gradeK (fun i => (m i).good_left)).gradeQ
      (fun i => (m i).good_right)
end AbsoluteHodge.Bridge.PP
