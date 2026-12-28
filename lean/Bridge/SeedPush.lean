module
public import Bridge.SeedSchedule
public import OAI.NumberTheory.Transcendence.PeriodBounds.ArithmeticOrbits.Dyadic.Matrices
public import OAI.NumberTheory.Transcendence.PeriodBounds.DigitWindows.WireGrading

/-! Exact identities for the measured quotient and scalar rows, in
the reference and moving markings. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge
open Filter Matrix OAI.NumberTheory.Transcendence
open PeriodBounds PeriodBounds.LimitStates PeriodBounds.ArithmeticOrbits
open PeriodBounds.SchwarzBounds PeriodBounds.DigitWindows
open scoped Alphabet
attribute [local instance] binary
local notation "Z" => ℤ_[2]
variable {S : Scale ℕ} {I J L : Type} [Fintype I] [Fintype J] [Fintype L]
    (C : LabelOperators S) (K : ℕ → Region) [S.Brief K]

abbrev bandPush (B : ℕ → Matrix J I Z) (X : C.Obj (fun n => CTag I (K n))) :
    C.Obj (fun n => CTag J (K n)) :=
  C.back (fun n => copP (K n) (B n)ᵀ) X

theorem bandPush_comp (B : ℕ → Matrix J I Z) (A : ℕ → Matrix L J Z)
    (X : C.Obj (fun n => CTag I (K n))) :
    bandPush C K A (bandPush C K B X) = bandPush C K (fun n => A n * B n) X := by
  simp only [bandPush, Matrix.transpose_mul,copP_mul,C.back_comp]

theorem bandPush_size (B : ℕ → Matrix J I Z) (X : C.Obj (fun n => CTag I (K n))) :
    C.size (bandPush C K B X) ≤ C.size X := by
  have e := C.size_exchange (fun n => copP (K n) (B n)ᵀ) ⊥ X
  rw [bot_sup_eq,C.size_bot,zero_add] at e
  exact le_trans (le_add_of_nonneg_left (C.size_nonneg _)) e.le

theorem bandPush_relay [DecidableEq I] (B : ℕ → Matrix J I Z) (g : ℕ → GL I Z)
    (X : C.Obj (fun n => CTag I (K n))) :
    bandPush C K B (C.run (fun n => relay (K n) (g n)) X) =
      bandPush C K (fun n => B n * (g n)⁻¹.val) X := by
  let e n := relay (K n) (g n)
  apply eq_of_forall_ge_iff
  intro Y
  rw [bandPush,bandPush,C.back_le_iff,C.back_le_iff]
  have key (n) : copP (K n) (B n * (g n)⁻¹.val)ᵀ =
      (e n).symm.toAddMonoidHom.comp (copP (K n) (B n)ᵀ) := by
    rw [Matrix.transpose_mul,copP_mul,← relay_symm]
  simp only [key]
  refine ⟨(C.arrow_run_symm e X).comp, fun h => ?_⟩
  refine ((C.arrow_run e X).comp h).congr fun n => ?_
  exact AddMonoidHom.ext fun _ => (e n).apply_symm_apply _

end AbsoluteHodge.Bridge
