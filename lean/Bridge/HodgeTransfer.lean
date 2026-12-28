module
public import Bridge.HodgeBalance
public import OAI.NumberTheory.Transcendence.PeriodBounds.ArithmeticOrbits.Dyadic.MarkEstimates
import OAI.NumberTheory.Transcendence.PeriodBounds.FlagInterpolation.OrientationComparisonProofs
import OAI.NumberTheory.Transcendence.PeriodBounds.FlagInterpolation.ScaleBounds
import OAI.NumberTheory.Transcendence.PeriodBounds.FlagInterpolation.FlagCalculus

/-! Transport the standard profile along saturated integral arrows.
Only the contravariant digit maps need the indicated ranks. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.PP
open OAI.NumberTheory.Transcendence.PeriodBounds
open OAI.NumberTheory.Transcendence.Schanuel.MovingFlags
open Filter LimitStates FlagInterpolation FullBand SchwarzBounds DigitWindows Matrix
open scoped Alphabet
variable [Digit] [Lens] [Nesting] {I J : Type} [Fintype I] [Fintype J]
    {S : Scale ℕ} {k : LogScale S.U} {N : ℕ} (t : Tint S k N)
    {X : Pack S.U I} {Y : Pack S.U J}

theorem balanced_standard (tr : S.Trace k) (v : X.Valid N) (h : t.L.form X = 0)
    (side : LeftCold (t.L.state X) ∨ RightHot (t.L.state X)) :
    Standard (t.L.state X) := by
  obtain ⟨M,hm⟩ := inScale_some X.wt
  have bal : Balance (t.L.state X) (horizon N M) := by
    intro R r hr box
    have wide : Wide t.B N M R := wide_box box (neg_le_neg hr) hr
    have eq := t.lights.length v hm wide
    rw [h,map_zero,add_zero,ceilR_box (B := t.B) box] at eq
    refine eq.trans ?_
    simp only [Nat.card_eq_fintype_card,Fintype.card_prod,Fintype.card_bool,
      Nat.cast_mul,Nat.cast_ofNat,map_mul,map_natCast,map_ofNat]
    ring
  have pair := complete_sides (B := t.B) tr bal side
  exact ⟨fun box le => (pair box).1 le,fun box le => (pair box).2 le⟩

theorem standard_sub (tr : S.Trace k) (f : ℕ → Matrix J I ℤ)
    (v : X.Valid N) (u : Y.Valid N) (a : X.Arrow k Y (matrixGerm S.U f))
    (sat : ∀ r : ℕ → Region, ∀ᶠ i in S.U, Function.Surjective (copZ (r i) (f i)ᵀ))
    (h : t.L.form X = 0) (st : Standard (t.L.state Y)) : Standard (t.L.state X) := by
  refine balanced_standard t tr v h (.inl ?_)
  intro R l r box le
  let _ := box.narrow_word
  have cold : t.obj R Y = ⊥ := Subtype.ext (st.cold box le)
  have e := t.C.le_forward_iff.mpr (t.aimed R f v u a)
  rw [cold,t.C.forward_bot_surjective (sat R)] at e
  have eq : t.obj R X = ⊥ := bot_unique e
  exact congrArg Subtype.val eq

theorem standard_quot (tr : S.Trace k) (f : ℕ → Matrix J I ℤ)
    (v : X.Valid N) (u : Y.Valid N) (a : X.Arrow k Y (matrixGerm S.U f))
    (sat : ∀ r : ℕ → Region, ∀ᶠ i in S.U, Function.Injective (copZ (r i) (f i)ᵀ))
    (h : t.L.form Y = 0) (st : Standard (t.L.state X)) : Standard (t.L.state Y) := by
  refine balanced_standard t tr u h (.inr ?_)
  intro R l r box le
  let _ := box.narrow_word
  have hot : t.obj R X = ⊤ := Subtype.ext (st.hot box le)
  have e := t.C.back_le_iff.mpr (t.aimed R f v u a)
  rw [hot,t.C.back_top_injective (sat R)] at e
  have eq : t.obj R Y = ⊤ := top_unique e
  exact congrArg Subtype.val eq

#print axioms standard_sub
#print axioms standard_quot
end AbsoluteHodge.Bridge.PP
