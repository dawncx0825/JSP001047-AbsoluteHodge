module
public import Bridge.HodgeSplit

/-! Fixed rational splittings suffice on both sides of a subquotient. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.PP
open OAI.NumberTheory.Transcendence.PeriodBounds
open OAI.NumberTheory.Transcendence.Schanuel.MovingFlags
open Filter LimitStates FlagInterpolation FullBand SchwarzBounds DigitWindows Matrix
open scoped Alphabet
variable [Digit] [Lens] [Nesting] {I J : Type} [Fintype I] [Fintype J]
    [DecidableEq I] [DecidableEq J]
    {S : Scale ℕ} {k : LogScale S.U} {N : ℕ} (t : Tint S k N)
    {X : Pack S.U I} {Y : Pack S.U J}
local notation "rat" => Int.castRingHom ℚ

omit [DecidableEq J] in
theorem rational_sub (tr : S.Trace k) (f : Matrix J I ℤ)
    (v : X.Valid N) (u : Y.Valid N) (a : X.Arrow k Y (matrixGerm S.U fun _ => f))
    (split : ∃ g : Matrix I J ℚ, g * f.map rat = 1)
    (h : t.L.form X = 0) (st : Standard (t.L.state Y)) : Standard (t.L.state X) := by
  obtain ⟨g,eq⟩ := split
  obtain ⟨b,n,hn,hb⟩ := denominator g
  have adj : b.map rat * f.map rat = (n:ℚ) • (1 : Matrix I I ℚ) := by
    rw [hb,Matrix.smul_mul,eq]
  refine balanced_standard t tr v h (.inl ?_)
  intro R l r box le
  let _ := box.narrow_word
  have cold : t.obj R Y = ⊥ := Subtype.ext (st.cold box le)
  have arrow := t.aimed R (fun _ => f) v u a
  rw [cold] at arrow
  have other : t.C.Map (fun i => copZ (R i) bᵀ) ⊥ ⊥ := t.C.arrow_bot ..
  have e := t.C.le_forward_iff.mpr (arrow.comp other)
  rw [funext (fun i => scalar_comp f b adj (R i)),(scalar_ends (I := I) t.C R tr hn).1] at e
  have eq0 : t.obj R X = ⊥ := bot_unique e
  exact congrArg Subtype.val eq0

omit [DecidableEq I] in
theorem rational_quot (tr : S.Trace k) (f : Matrix J I ℤ)
    (v : X.Valid N) (u : Y.Valid N) (a : X.Arrow k Y (matrixGerm S.U fun _ => f))
    (split : ∃ g : Matrix I J ℚ, f.map rat * g = 1)
    (h : t.L.form Y = 0) (st : Standard (t.L.state X)) : Standard (t.L.state Y) := by
  obtain ⟨g,eq⟩ := split
  obtain ⟨b,n,hn,hb⟩ := denominator g
  have adj : f.map rat * b.map rat = (n:ℚ) • (1 : Matrix J J ℚ) := by
    rw [hb,Matrix.mul_smul,eq]
  refine balanced_standard t tr u h (.inr ?_)
  intro R l r box le
  let _ := box.narrow_word
  have hot : t.obj R X = ⊤ := Subtype.ext (st.hot box le)
  have arrow := t.aimed R (fun _ => f) v u a
  rw [hot] at arrow
  have other : t.C.Map (fun i => copZ (R i) bᵀ) ⊤ ⊤ := t.C.arrow_top ..
  have e := t.C.back_le_iff.mpr (other.comp arrow)
  rw [funext (fun i => scalar_comp b f adj (R i)),(scalar_ends (I := J) t.C R tr hn).2] at e
  have eq0 : t.obj R Y = ⊤ := top_unique e
  exact congrArg Subtype.val eq0

#print axioms rational_sub
#print axioms rational_quot
end AbsoluteHodge.Bridge.PP
