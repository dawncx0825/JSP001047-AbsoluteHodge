module
public import Bridge.RankShell
public import OAI.NumberTheory.Transcendence.PeriodBounds.ArithmeticOrbits.Dyadic.Test
public import OAI.NumberTheory.Transcendence.PeriodBounds.ArithmeticOrbits.Dyadic.Matrices

/-! Fu (2612.01938v1), Lemma 4.1 at two. The arrows are actual
LabelOperators.Map on both copies. A left inverse on the short band
suffices, so no independent size postulate for injections is needed. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.RankTest
open Matrix Filter OAI.NumberTheory.Transcendence
open PeriodBounds PeriodBounds.DigitWindows PeriodBounds.LimitStates
open scoped Alphabet
attribute [local instance] ArithmeticOrbits.InsertionMatch.dyadic
set_option maxHeartbeats 1100000
local notation "Z" => ℤ_[2]
variable {I : Type} [Fintype I] [DecidableEq I]

theorem split_column (A : Matrix I Unit Z) (s : ℕ)
    (small : ∀ i, ‖A i ()‖ ≤ ((2:ℝ)^s)⁻¹) (sharp : ∃ i, ‖A i ()‖ = ((2:ℝ)^s)⁻¹) :
    ∃ (B : Matrix I Unit Z) (R : Matrix Unit I Z), A = ((2:Z)^s) • B ∧ R * B = 1 := by
  classical
  have dvd (i : I) : (2:Z)^s ∣ A i () := by
    rw [← Ideal.mem_span_singleton]
    have h := (PadicInt.norm_le_pow_iff_mem_span_pow (A i ()) s).mp
    norm_num at h
    exact h (small _)
  choose b hb using dvd
  obtain ⟨j,hj⟩ := sharp
  have unit : IsUnit (b j) := by
    rw [PadicInt.isUnit_iff]
    rw [hb,norm_mul,norm_pow] at hj
    have hn : ‖(2:Z)‖ = (2:ℝ)⁻¹ := by
      simpa using (PadicInt.norm_p (p := 2))
    rw [hn,inv_pow] at hj
    exact (mul_eq_left₀ (by positivity : ((2:ℝ)^s)⁻¹ ≠ 0)).mp hj
  refine ⟨of (fun i _ => b i),of (fun _ i => if j = i then Ring.inverse (b j) else 0),?_,?_⟩
  · ext i ⟨⟩
    exact hb i
  · ext ⟨⟩ ⟨⟩
    simp [mul_apply,ite_mul,Ring.inverse_mul_cancel _ unit]

variable {S : Scale ℕ} {K L : ℕ → Region} [S.Brief K] [S.Brief L]
local notation "Key" => ArithmeticOrbits.InsertionMatch.Key

theorem subtraction (C : LabelOperators S)
    (P : C.Obj (Key Unit K)) (Y : C.Obj (Key I K))
    (len : ∀ n, (K n).len = (L n).len + (L n).len)
    (room : 0 < S.span (Key Unit L))
    (upper : C.forward (fun n => fall _ (K n) (L n)) P = ⊥)
    (lower : C.back (fun n => rise _ (L n) (K n)) Y = ⊤)
    (v w : ℕ → Matrix I Unit Z)
    (hv : C.Map (fun n => copP (K n) (v n)) P Y)
    (hw : C.Map (fun n => copP (K n) (w n)) P Y)
    (small : ∀ n i, ‖(w n - v n) i ()‖ ≤ ((2:ℝ)^(L n).len)⁻¹)
    (sharp : ∀ n, ∃ i, ‖(w n - v n) i ()‖ = ((2:ℝ)^(L n).len)⁻¹) : False := by
  choose B R hB hR using fun n => split_column (w n - v n) _ (small n) (sharp n)
  have cut : C.Map (fun n => copP (L n) (B n)) (⊥ : C.Obj (Key Unit L)) ⊤ := by
    rw [← upper,← lower,C.arrow_forward_iff,C.arrow_back_iff]
    refine (hw.sub hv).congr fun n => ?_
    change copP _ _ - copP _ _ = _
    have diff : copP (K n) (w n) - copP (K n) (v n) = copP (K n) (w n - v n) :=
      (map_sub (AddMonoidHom.mk' (copP (K n)) (copP_add (K n))) _ _).symm
    rw [diff,hB]
    have cutlen : (K n).len - (L n).len = (L n).len := by rw [len];omega
    have fact := copP_through (K n) (L n) (by rw [len];omega) (B n)
    rw [cutlen] at fact
    refine fact.trans ?_
    congr 1
    exact AddMonoidHom.ext fun _ => fall_opP ..
  have left : C.Map (fun n => copP (L n) (R n)) ⊤ ⊤ := C.arrow_top ..
  have eq : (⊤ : C.Obj (Key Unit L)) = ⊥ := by
    refine le_antisymm (C.arrow_id_iff.mp ((left.comp cut).congr ?_)) bot_le
    intro n
    rw [← copP_mul,hR,copP_one]
  rw [← C.size_top,eq,C.size_bot] at room
  exact (lt_irrefl _ room)

#print axioms subtraction
end AbsoluteHodge.Bridge.RankTest
