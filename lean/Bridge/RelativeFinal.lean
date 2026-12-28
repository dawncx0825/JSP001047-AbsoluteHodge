module
public import Bridge.RelativeJoint
public import Bridge.RelativePrescribed

/-! A variant of the criterion that allows a reducible quotient. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.Affine.Pencil
open AlgebraicGeometry CategoryTheory Limits Filter Set
open OAI.NumberTheory.Transcendence IteratedPeriods
open Scheme.Hom LineBundle Scheme.IdealSheafData
set_option maxHeartbeats 2000000

open Groups PeriodBounds PeriodBounds.MarkedSystems PeriodBounds.GeometricFamilies
open RankTest.Tate Betti Disk
attribute [local instance] AnRegular.assembled Poincare.assembled

def JointRestrictions {W : Hall} {M : AffineCompactification W.A} {a : ℕ}
    (A : PencilModel W M a) : Prop :=
  Nonempty (Fin A.B.rank) ∧ ∃ (Z : SchFT A.Q.H.A) (d : ℕ)
    (k : Marking A.Q.H Unit (Cell.single Z) (2*(d:ℤ))) (R : HodgeSystem 2 A.Q.H Unit),
    Smooth Z.π ∧ IsProjective Z.π ∧ (∀ z, Z.π.rdim z = d) ∧
    k.DefinesRail R ∧ R.Integral ∧ R.BettiIntegral ∧
    Joint A.Q.C A.B.V ((R.tensor (line A.Q.H d)).pull (down A.Q.C))

theorem JointRestrictions.supply {W : Hall} {M : AffineCompactification W.A} {a : ℕ}
    {A : PencilModel W M a} (h : JointRestrictions A) : DualSupply A.Q.C A.B.V := by
  obtain ⟨ne,Z,d,k,R,sm,pr,dim,rail,ar,bet,joint⟩ := h
  exact joint_supply A.B.pol A.Q.faithful sm pr dim rail ar bet joint

def MovingComparison : Prop :=
  ∀ (H : Hall), Function.Injective H.a →
  ∀ (M : AffineCompactification H.A) (a n : ℕ) [Nonempty (Fin n)]
    (b : Marking H (Fin n) (Cell.single M.U) (2*(a:ℤ))) (R : HodgeSystem 2 H (Fin n)),
    0 < a → ∀ e : 2*(a:ℤ) = (M.d : ℤ), IsAffine M.U.X →
    (∀ s, Nonempty (M.U.pt (H.seat (H.loc s)))) →
    b.Lattice → b.DefinesRail R → R.Integral → R.BettiIntegral →
    ∃ (A : PencilModel H M a) (sp : Before (i := 2*(a:ℤ)) A) (z : ℂ),
      (RelatedCycles A ∨ JointRestrictions A) ∧ Comparison b e A (RankTest.middleTwist R a) sp z

theorem boundary_of_moving_comparison (h : MovingComparison) : BoundaryRealization := by
  intro H inj M a n ne b R pos e af pt l rail i t
  obtain ⟨A,sp,z,cycles,cmp⟩ := h H inj M a n b R pos e af pt l rail i t
  exact at_boundary b e A _ (cycles.elim (supply_of_cycles A e) JointRestrictions.supply) cmp

theorem absolute_of_moving_comparison (h : MovingComparison) : JSP001047 :=
  absolute_of_boundary (boundary_of_moving_comparison h)


#print axioms JointRestrictions.supply
#print axioms boundary_of_moving_comparison
#print axioms absolute_of_moving_comparison
end AbsoluteHodge.Bridge.Affine.Pencil
