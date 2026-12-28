module
public import Bridge.SeedRows
public import Bridge.OrbitMinorCert

/-! A translated marking measures the specified row on every
digit interval shorter than the precision of the marked orbit. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge
open Filter Matrix OAI.NumberTheory.Transcendence OrbitMinor
open PeriodBounds PeriodBounds.LimitStates PeriodBounds.ArithmeticOrbits
open PeriodBounds.SchwarzBounds PeriodBounds.DigitWindows
open scoped Alphabet
attribute [local instance] binary
local notation "Z" => ℤ_[2]
variable {S : Scale ℕ} {I : Type} [Fintype I] [DecidableEq I] {q : ℕ}
    (C : LabelOperators S) (K L : ℕ → Region) [S.Brief K] [S.Brief L]
    {G : ℕ → Type*} [∀ n, Group (G n)] {ρ : ∀ n, G n →* GL I Z} {e : I → ℤ}
    (p : ∀ n, Pivot (orbit (ρ n) e) q)

theorem slot_origin (x : ∀ n, G n) (g : ℕ → GL I Z) (hg : ∀ n, g n = ρ n (x n))
    (X : C.Obj (fun n => CTag I (K n))) :
    bandPush C K (fun n => oneRow ((p n).coeff (x n)))
      (bandPush C K (fun n => (p n).T) (C.run (fun n => relay (K n) (g n)) X)) =
      bandPush C K (fun _ => oneRow (fun i => (e i : Z))) X := by
  rw [bandPush_relay,bandPush_comp]
  congr 1
  funext n
  rw [hg,← (p n).coordinate]
  exact Matrix.ext fun _ j => congrFun ((p n).recover (x n)) j

theorem slot_pane (i : Fin q) (x : ∀ n, G n) (g : ℕ → GL I Z) (hg : ∀ n, g n = ρ n (x n))
    (m : ℕ → ℕ) (hlen : ∀ᶠ n in S.U, (L n).len ≤ m n)
    (hm : ∀ n, GeneralLinearGroup.map (PadicInt.toZModPow (m n)) ((p n).induced (x n)) =
      GeneralLinearGroup.map (PadicInt.toZModPow (m n)) ((p n).induced ((p n).pick i)))
    (X : C.Obj (fun n => CTag I (K n))) :
    bandPush C L (fun _ => oneSlot i) (C.pane L
      (bandPush C K (fun n => (p n).T) (C.run (fun n => relay (K n) (g n)) X))) ≤
      C.pane L (bandPush C K (fun _ => oneRow (fun j => (e j : Z))) X) := by
  have hh : ∀ᶠ n in S.U, ∀ j k, PadicInt.toZModPow (m n) (oneSlot i j k) =
      PadicInt.toZModPow (m n) (oneRow ((p n).coeff (x n)) j k) := by
    refine .of_forall fun n j k => ?_
    have h := congrFun ((p n).hit_mod _ i (x n) (hm n)) k
    by_cases he : k = i
    · subst k; simpa [oneSlot,oneRow] using h.symm
    · simpa [oneSlot,oneRow,he] using h.symm
  rw [bandPush_mod C L _ _ m hlen hh, ← slot_origin C K p x g hg X]
  exact bandPush_pane C K L _ _

end AbsoluteHodge.Bridge
