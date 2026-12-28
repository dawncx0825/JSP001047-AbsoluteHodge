module
public import Bridge.ScreenPPGlowEdge
public import OAI.NumberTheory.Transcendence.PeriodBounds.CuspComparison.ShearDetection

/-! A fractional query on a sheared digit label differs from its linear expansion by a bounded carry in a fixed finite set. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.PP

open OAI.NumberTheory.Transcendence.PeriodBounds
open OAI.NumberTheory.Transcendence.Schanuel.Circuit
open OAI.NumberTheory.Transcendence.Schanuel.MovingFlags
open StateSpace Filter _root_.Topology LimitStates CuspComparison FullBand Arena
open scoped Alphabet

attribute [local instance] FullBandLaws.holds

variable [Digit] {I : Type} [Fintype I] {J : Region} {L : DigitBand I}

abbrev CarryDigit := Set.Icc (-3 : ℤ) 3

lemma word_offset (h : 0 ≤ J.hi) (x y : Word J) :
    ∃ j : ℤ, (x-y).xy = x.xy - y.xy + j := by
  have eq := DigitRing.frac_add (x-y) y
  rw [sub_add_cancel] at eq
  rw [Word.xy_eq, Word.xy_eq, Word.xy_eq]
  rcases eq with e | e
  · exact ⟨0,by rw [e]; push_cast; ring⟩
  · have t : tick J.hi = (Digit.val : ℝ)^J.hi.toNat := by
      rw [← tick_nat, Int.toNat_of_nonneg h]
    refine ⟨(Digit.val : ℤ)^J.hi.toNat,?_⟩
    push_cast
    rw [← t]
    linear_combination -tick J.hi * e

lemma carry_word (h : 0 ≤ J.hi) (x y : Word J) :
    ∃ j : CarryDigit, Int.fract (x-y).xy = Int.fract x.xy - Int.fract y.xy + (j.val:ℝ) := by
  obtain ⟨l,e⟩ := word_offset h x y
  let j := l + ⌊x.xy⌋ - ⌊y.xy⌋ - ⌊(x-y).xy⌋
  have z : Int.fract (x-y).xy = Int.fract x.xy - Int.fract y.xy + (j:ℝ) := by
    unfold Int.fract j
    push_cast
    linarith
  have a : (-3:ℝ) ≤ j ∧ (j:ℝ) ≤ 3 := by
    have hx := Int.fract_nonneg x.xy
    have hy := Int.fract_nonneg y.xy
    have hz := Int.fract_nonneg (x-y).xy
    have hX := Int.fract_lt_one x.xy
    have hY := Int.fract_lt_one y.xy
    have hZ := Int.fract_lt_one (x-y).xy
    constructor <;> linarith
  exact ⟨⟨j, by exact_mod_cast a⟩,z⟩

lemma carry_row (h : Straddles L) (q : Query I) :
    ∃ f : Labels L × Labels L → I → CarryDigit, ∀ p,
      ask q (shear id p).2 = ask q p.2 + (-ask q p.1) + q (fun i => ((f p i).val : ℝ)) := by
  choose f hf using fun (p : Labels L × Labels L) i => carry_word (h.apply i).2 (p.2 i) (p.1 i)
  refine ⟨f, fun p => ?_⟩
  rw [shear_apply,ask,ask,ask,← sub_eq_add_neg, ← map_sub, ← map_add]
  exact congrArg q (funext (hf p))

lemma carry_price (q : Query I) {A : Arena} [A.Fold] {m : Meter A} {k : ℝ} {toll : ℝ → ℝ}
    (h : m.Laws k toll) (t : Therm) (hs : Straddles L)
    {a b : A (Labels L)} (ha : Lower t.l a) (hb : Lower t.l b)
    {Q : Type} [Alphabet Q] {w : Q → ℂ} (e : EvenList w) {d : ℝ} (hd : 0 ≤ d)
    (hw : ∀ z, ‖w z‖ ≤ d) :
    m.fee t.u a (tone (ask q) w) ≤ 2 * m.fee t.u b (tone (ask q) w) +
      2 * displacement id a b + (4 * (‖q‖ * 3 * d) + 2 * (t.u-t.l) * √(width (I → CarryDigit))) := by
  obtain ⟨f,hf⟩ := carry_row hs q
  have z (r : I → CarryDigit) : ‖q (fun i => ((r i).val:ℝ))‖ ≤ ‖q‖ * 3 := by
    refine (q.le_opNorm _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
    apply (pi_norm_le_iff_of_nonneg (by norm_num : (0:ℝ) ≤ 3)).mpr
    intro i
    rw [Real.norm_eq_abs, abs_le]
    exact_mod_cast (show (-3:ℤ) ≤ (r i).val ∧ (r i).val ≤ 3 from (r i).property)
  have c := h.pull t.le ha hb (ask q) (fun x => -ask q x) (shear id) f
    (fun r => q (fun i => ((r i).val:ℝ))) hf hd (by positivity) z e hw
  rw [show tone (fun x : Labels L => -ask q x) w = (fun x z => -(tone (ask q) w x z)) by funext x z; simp [tone], h.neg] at c
  exact c

end AbsoluteHodge.Bridge.PP
