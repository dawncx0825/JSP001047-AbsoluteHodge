module
public import Bridge.RelativeComparison

/-! The still missing inputs must hold for the same pencil. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.Affine.Pencil
open AlgebraicGeometry CategoryTheory Limits Filter Set
open OAI.NumberTheory.Transcendence IteratedPeriods
open Scheme.Hom LineBundle Scheme.IdealSheafData
set_option maxHeartbeats 2000000

open Groups PeriodBounds PeriodBounds.MarkedSystems PeriodBounds.GeometricFamilies
open RankTest.Tate Betti Disk
attribute [local instance] AnRegular.assembled Poincare.assembled

def RelatedCycles {W : Hall} {M : AffineCompactification W.A} {a : ℕ}
    (A : PencilModel W M a) : Prop :=
  IrredAtHome A.Q.C A.B.V.toArithmeticSystem ∧
  ∃ (Z : SchFT A.Q.H.A) (_ : Smooth Z.π) (_ : IsProjective Z.π)
    (_ : ConnectedSpace (Z.pt (A.Q.H.seat (A.Q.H.loc A.Q.H.zero))))
    (i j : Z ⟶ A.Q.member),
    (∀ z, Z.π.rdim z = a) ∧
    (∀ v, Restricted A.Q.arrow A.Q.m (A.Q.C.gate.lift A.Q.H.zero) v →
      restriction i v = restriction j v) ∧
    ∃ v, restriction i v ≠ restriction j v

theorem supply_of_cycles {W : Hall} {M : AffineCompactification W.A} {a : ℕ}
    (A : PencilModel W M a) (e : 2*(a:ℤ) = (M.d : ℤ)) (h : RelatedCycles A) :
    DualSupply A.Q.C A.B.V := by
  obtain ⟨ir,Z,sm,pr,co,i,j,d,same,diff⟩ := h
  exact A.B.supply e ir d i j same diff

def PencilCriterion : Prop :=
  ∀ (H : Hall), Function.Injective H.a →
  ∀ (M : AffineCompactification H.A) (a n : ℕ) [Nonempty (Fin n)]
    (b : Marking H (Fin n) (Cell.single M.U) (2*(a:ℤ))) (R : HodgeSystem 2 H (Fin n)),
    0 < a → ∀ e : 2*(a:ℤ) = (M.d : ℤ), IsAffine M.U.X →
    (∀ s, Nonempty (M.U.pt (H.seat (H.loc s)))) →
    b.Lattice → b.DefinesRail R → R.Integral → R.BettiIntegral →
    ∃ (A : PencilModel H M a) (sp : Before (i := 2*(a:ℤ)) A) (z : ℂ),
      RelatedCycles A ∧ Comparison b e A (RankTest.middleTwist R a) sp z

theorem boundary_of_pencil (h : PencilCriterion) : BoundaryRealization := by
  intro H inj M a n ne b R pos e af pt l rail i t
  obtain ⟨A,sp,z,cycles,cmp⟩ := h H inj M a n b R pos e af pt l rail i t
  exact at_boundary b e A _ (supply_of_cycles A e cycles) cmp

theorem absolute_of_pencil (h : PencilCriterion) : JSP001047 :=
  absolute_of_boundary (boundary_of_pencil h)

#print axioms supply_of_cycles
#print axioms boundary_of_pencil
#print axioms absolute_of_pencil
end AbsoluteHodge.Bridge.Affine.Pencil
