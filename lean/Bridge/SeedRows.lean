module
public import Bridge.SeedPane
public import OAI.NumberTheory.Transcendence.PeriodBounds.LabelOperators.Products

/-! Measuring all the coordinate projections dominates the original size. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge
open Filter Matrix OAI.NumberTheory.Transcendence
open PeriodBounds PeriodBounds.LimitStates PeriodBounds.ArithmeticOrbits
open PeriodBounds.SchwarzBounds PeriodBounds.DigitWindows
open scoped Alphabet
attribute [local instance] binary
local notation "Z" => ℤ_[2]
variable {S : Scale ℕ} {I : Type} [Fintype I] [DecidableEq I]
    (C : LabelOperators S) (K : ℕ → Region) [S.Brief K]

def oneRow (a : I → Z) : Matrix Unit I Z := of (fun _ => a)

def oneSlot (i : I) : Matrix Unit I Z := oneRow (Pi.single i 1)

def joinSlots (R : Region) : (I → CTag Unit R) →+ CTag I R where
  toFun v x := v x.1 ((),x.2)
  map_zero' := rfl
  map_add' _ _ := rfl

omit [Fintype I] in
theorem join_single (i : I) (R : Region) :
    (joinSlots R).comp (AddMonoidHom.single _ i) = copP R (oneSlot i)ᵀ := by
  apply AddMonoidHom.ext
  intro x
  funext ⟨j,b⟩
  change (Pi.single i x : I → CTag Unit R) j ((),b) = _
  rw [copP_eq,cop,op_apply]
  by_cases he : j = i
  · subst j
    simp [Matrix.mulVec,dotProduct,Fintype.sum_prod_type,dbl_apply,dropP,oneSlot,oneRow]
  · simp [Matrix.mulVec,dotProduct,Fintype.sum_prod_type,dbl_apply,dropP,oneSlot,oneRow,he]

theorem bandPush_rows (X : C.Obj (fun n => CTag I (K n))) :
    C.size X ≤ ∑ i : I, C.size (bandPush C K (fun _ => oneSlot i) X) := by
  let Y (i : I) := bandPush C K (fun _ => oneSlot i) X
  let f (n : ℕ) := joinSlots (I := I) (K n)
  have hf : ∀ᶠ n in S.U, Function.Surjective (f n) :=
    .of_forall fun _ x => ⟨fun j b => x (j,b.2),rfl⟩
  rw [← C.size_back_surjective hf X,← C.size_packPi (X := fun (_ : I) n => CTag Unit (K n)) Y]
  apply C.size_strictMono.monotone
  rw [C.back_le_iff,C.arrow_from_packPi]
  intro i
  simp only [f,join_single]
  exact C.arrow_back _ X

end AbsoluteHodge.Bridge
