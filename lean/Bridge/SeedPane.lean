module
public import Bridge.SeedPush
public import OAI.NumberTheory.Transcendence.PeriodBounds.DigitWindows.Window
public import OAI.NumberTheory.Transcendence.Shared.PadicMod

/-! Restriction of an image to a digit interval and precision of its coefficients. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge
open Filter Matrix OAI.NumberTheory.Transcendence
open PeriodBounds PeriodBounds.LimitStates PeriodBounds.ArithmeticOrbits
open PeriodBounds.SchwarzBounds PeriodBounds.DigitWindows
open scoped Alphabet
attribute [local instance] binary
local notation "Z" => ℤ_[2]
variable {S : Scale ℕ} {I J : Type} [Fintype I] [Fintype J]
    (C : LabelOperators S) (K L : ℕ → Region) [S.Brief K] [S.Brief L]

theorem bandPush_pane (A : ℕ → Matrix J I Z) (X : C.Obj (fun n => CTag I (K n))) :
    bandPush C L A (C.pane L X) ≤ C.pane L (bandPush C K A X) := by
  apply C.back_le_iff.mpr
  exact LabelOperators.Map.pane_opP (M := fun n => dbl (A n)ᵀ)
    (C.arrow_back (fun n => copP (K n) (A n)ᵀ) X)

theorem bandPush_mod (A B : ℕ → Matrix J I Z) (m : ℕ → ℕ)
    (hlen : ∀ᶠ n in S.U, (L n).len ≤ m n)
    (he : ∀ᶠ n in S.U, ∀ i j, PadicInt.toZModPow (m n) (A n i j) =
      PadicInt.toZModPow (m n) (B n i j))
    (X : C.Obj (fun n => CTag I (L n))) :
    bandPush C L A X = bandPush C L B X := by
  apply C.back_congr _ X
  filter_upwards [hlen,he] with n hl h
  rw [copP_eq,copP_eq]
  congr 1
  ext i j
  change PadicInt.toZModPow _ (A n j i) = PadicInt.toZModPow _ (B n j i)
  rw [← PadicInt.zmod_cast_comp_toZModPow _ _ hl]
  simp only [RingHom.comp_apply,h]

end AbsoluteHodge.Bridge
