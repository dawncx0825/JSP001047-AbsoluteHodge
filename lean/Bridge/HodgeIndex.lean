module
public import OAI.NumberTheory.Transcendence.PeriodBounds.ArithmeticOrbits.Dyadic.MarkEstimates

/-! A fixed denominator costs bounded logarithmic width, hence zero
normalized width on an expanding sequence. No oddness assumption. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.PP
open OAI.NumberTheory.Transcendence.PeriodBounds
open OAI.NumberTheory.Transcendence.Schanuel.MovingFlags
open Filter LimitStates DigitWindows Function
open scoped Alphabet Topology
variable [Digit] {I : Type} [Fintype I] {c : ℕ}

theorem scalar_width (hc : 0 < c) (R : Region) :
    width (CTag I R) ≤ width (↥((c • AddMonoidHom.id (CTag I R)).range)) +
      width (I × Bool → Fin c) := by
  let f := c • AddMonoidHom.id (CTag I R)
  let L := I × Bool → Fin c
  let cover : f.range × L → CTag I R := fun p j => p.1.val j + ((p.2 j).val : Word R)
  have sur : Surjective cover := by
    intro x
    let y : CTag I R := fun j => ((x j).val / c : ℕ)
    refine ⟨(⟨f y,y,rfl⟩,fun j => ⟨(x j).val % c,Nat.mod_lt _ hc⟩),?_⟩
    funext j
    change (c • y) j + ((x j).val % c : ℕ) = x j
    rw [Pi.smul_apply,nsmul_eq_mul]
    unfold y
    rw [← Nat.cast_mul,← Nat.cast_add,Nat.div_add_mod,ZMod.natCast_zmod_val]
  have card := Nat.card_le_card_of_surjective cover sur
  rw [Nat.card_prod] at card
  have pos : 0 < Nat.card (CTag I R) := Nat.card_pos
  have h := Real.log_le_log (by exact_mod_cast pos : 0 < (Nat.card (CTag I R) : ℝ))
    (Nat.cast_le.mpr card)
  obtain ⟨a,b⟩ := not_or.mp (mt Nat.mul_eq_zero.mpr (pos.trans_le card).ne')
  rw [Nat.cast_mul,Real.log_mul (by positivity) (by positivity)] at h
  exact h

variable {S : Scale ℕ} {k : LogScale S.U} (C : LabelOperators S) (R : ℕ → Region) [S.Brief R]
local notation "W" => fun i => CTag I (R i)
local notation "F" => fun i => c • AddMonoidHom.id (CTag I (R i))

theorem scalar_full (tr : S.Trace k) (hc : 0 < c) :
    S.span (W) ≤ S.span (fun i => ↥((F) i).range) := by
  have tend := tr.weight_tendsto.mul_const (width (I × Bool → Fin c))
  rw [zero_mul] at tend
  have bound := (S.tendsto_span (fun i => ↥((F) i).range)).add tend
  rw [add_zero] at bound
  refine le_of_tendsto_of_tendsto (S.tendsto_span _) bound (.of_forall fun i => ?_)
  dsimp only
  rw [← mul_add]
  exact mul_le_mul_of_nonneg_left (scalar_width hc (R i)) (S.nonneg i)

theorem scalar_ends (tr : S.Trace k) (hc : 0 < c) :
    C.forward (F) ⊥ = ⊥ ∧ C.back (F) ⊤ = ⊤ := by
  have le := scalar_full (I := I) R tr hc
  constructor
  · symm
    apply C.eq_of_size_le bot_le
    rw [C.size_bot,C.size_forward_bot]
    exact sub_nonpos.mpr le
  · apply C.eq_of_size_le le_top
    rw [C.size_top,C.size_back_top]
    exact le

#print axioms scalar_ends
end AbsoluteHodge.Bridge.PP
