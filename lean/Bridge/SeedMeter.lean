module
public import Bridge.SeedSlot
public import Bridge.SeedCuts
public import OAI.NumberTheory.Transcendence.PeriodBounds.SchwarzBounds.FormulaTranslation

/-! The finite list of size tests in the language accepted by FullAt. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge
open Filter Matrix OAI.NumberTheory.Transcendence
open PeriodBounds PeriodBounds.LimitStates PeriodBounds.ArithmeticOrbits
open PeriodBounds.SchwarzBounds PeriodBounds.DigitWindows
open scoped Alphabet
attribute [local instance] binary
local notation "Z" => ℤ_[2]
variable {S : Scale ℕ} {I : Type} [Fintype I] {q : ℕ}
    {H : ℕ → Region} [S.Brief H] {m : ℕ → ℕ}
    (a : DigitCuts S H m) (T : ℕ → Matrix (Fin q) I Z)

def slotTest (d : a.D × Fin q) (t : Table S (fun _ : Unit => I)) : ℝ :=
  t.C.size (bandPush t.C (a.L d.1) (fun _ => oneSlot d.2)
    (t.C.pane (a.L d.1) (bandPush t.C H T (t.read () H))))

theorem slotTest_measure {l r : ℝ} (h : S.Box H l r) (d : a.D × Fin q) :
    Measurement (slotTest a T d) := by
  apply Measurement.size
  refine .back _ ?_ (.base (.cold (Few.tag S Unit _)))
  refine .forward _ ?_ (.base (.hot (Few.tag S (Fin q) _)))
  refine .back _ ?_ (.base (.cold (Few.tag S (Fin q) (fun n => (H n).high ((a.L d.1 n).lo)))))
  exact .back _ (.base (.read () h)) (.base (.cold (Few.tag S (Fin q) _)))

theorem slotTest_total (t : Table S (fun _ : Unit => I)) :
    t.C.size (bandPush t.C H T (t.read () H)) ≤
      ∑ i, ∑ d, slotTest a T (d,i) t := by
  rw [a.total (I := Fin q),Finset.sum_comm (s := Finset.univ (α := Fin q))]
  exact Finset.sum_le_sum fun d _ => bandPush_rows t.C (a.L d) _

end AbsoluteHodge.Bridge
