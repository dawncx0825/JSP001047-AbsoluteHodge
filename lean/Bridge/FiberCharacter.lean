module
public import Bridge.EtaleTwist
public import Bridge.Galois
public import Geometry.Character

/-! The Tate factor at a chosen algebraic point, in both realizations. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge
open OAI.NumberTheory.BirchSwinnertonDyer
open BSD Plate OAI.NumberTheory.Transcendence Groups MumfordTate.Spec
variable {K : Type} [Field K] [Algebra K Qbar] (τ : Gal(Qbar/K))
local notation "b" => algebraMap K Qbar
local notation "q" => qbarComplex.toRingHom

def absolute : GalAbs ℚ :=
  AlgEquiv.ofRingEquiv (f := τ.toRingEquiv) (map_ratCast τ.toRingEquiv)

theorem absolute_fixes : absolute τ ∈ fixer b :=
  (mem_fixer _ _).mpr (RingHom.ext τ.commutes)

variable [IsAlgClosure K Qbar]
abbrev two : Nat.Primes := ⟨2,Nat.prime_two⟩

theorem fiber_character (j : ℕ) :
    fiberCharacter two j (t := q) (s := arch b) rfl τ =
      cycl₂ (absolute τ) ^ (j:ℤ) := by
  have e : (q).comp b = arch b := rfl
  obtain ⟨σ,hσ⟩ := galAt_exists e τ
  rw [fiberCharacter_apply e two j τ σ hσ, zpow_natCast]
  have h : (galCEqv σ.val).toAlgHom.comp qbarComplex =
      qbarComplex.comp (absolute τ).toAlgHom := AlgHom.ext hσ
  have a := factor_eq _ _ _ h two j
  rw [show (qbarComplex.comp (absolute τ).toAlgHom).toRingHom =
    (q).comp (absolute τ).toAlgHom.toRingHom from rfl, swapGal_qbar] at a
  exact a

end AbsoluteHodge.Bridge
