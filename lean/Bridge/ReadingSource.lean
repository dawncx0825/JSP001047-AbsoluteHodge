module
public import Bridge.DyadicCenter

/-! Normalization of the arithmetic action on the central fibre. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.Affine.Pencil.PencilModel
open AlgebraicGeometry CategoryTheory
open OAI.NumberTheory.Transcendence IteratedPeriods
open PeriodBounds PeriodBounds.MarkedSystems PeriodBounds.GeometricFamilies Betti Cell
attribute [local instance] AnRegular.assembled Poincare.assembled
variable {W : Hall} {M : AffineCompactification W.A} {a : ℕ} (A : PencilModel W M a)
    {I : Type} [Fintype I] [DecidableEq I]
    (b : Marking W I (single M.U) M.d)
    (X : HodgeSystem 2 W (I × Unit))
local notation "S₀" => overMark M W.zero
local notation "Q₀" => A.Q
local notation "D₀" => A.Q.H
abbrev centerVector (j : I × Unit) : cohom ℚ (S₀).special M.d :=
  Pencil.columns M b rfl W.zero (fun t => (Pi.single j 1 : I × Unit → ℚ) (t,()))

def CenterArithmetic : Prop :=
  ∀ (σ : ℂ ≃+* ℂ) (k : ∀ t, σ ((D₀).loc (D₀).zero t) = (D₀).loc (D₀).zero t) (j : I × Unit),
    ((HodgeSystem.tate 2 (D₀) a).tr (D₀).zero (D₀).zero ((D₀).via σ.toRingHom k)).val () () •
      (((Q₀).centralAction σ.toRingHom k).pullET 2 M.d (A.centralET M.d (centerVector b j))) =
        ∑ u, ((X.pull A.route).dual.tr (D₀).zero (D₀).zero ((D₀).via σ.toRingHom k)).val u j •
          A.centralET M.d (centerVector b u)
#print axioms CenterArithmetic
end AbsoluteHodge.Bridge.Affine.Pencil.PencilModel
