module
public import Bridge.SeedBoundaryTest
import OAI.NumberTheory.Transcendence.PeriodBounds.GeometricFamilies.VariationProofs
import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.CompatibleClosure

/-! Reduce AffineSeed and the full original problem to the moving
boundary of a specified relative SNC compactification. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.RankTest.Tate
open AlgebraicGeometry CategoryTheory Matrix Filter
open OAI.NumberTheory.Transcendence Groups PeriodBounds MarkedSystems GeometricFamilies Puiseux
open Disk Disk.Shore AbsoluteHodge.Bridge.Affine
set_option maxHeartbeats 2500000
variable {W : Hall} {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
open IteratedPeriods

def BoundaryRealization : Prop :=
  ∀ (H : Hall), Function.Injective H.a →
  ∀ (M : AffineCompactification H.A) (a n : ℕ) [Nonempty (Fin n)]
    (b : Marking H (Fin n) (Cell.single M.U) (2*(a:ℤ))) (R : HodgeSystem 2 H (Fin n)),
    0 < a → ∀ e : 2*(a:ℤ) = (M.d : ℤ), IsAffine M.U.X →
    (∀ s, Nonempty (M.U.pt (H.seat (H.loc s)))) →
    b.Lattice → b.DefinesRail R → R.Integral → R.BettiIntegral →
    AtBoundary M b e (middleTwist R a)

theorem affine_seed_of_boundary (test : BoundaryRealization) : AffineSeed := by
  intro W _ Z a n hn b A pos sm aff dim _ hz lat rail j k
  obtain ⟨H,f,M,c,x,pt,hi,d,af,_,l,r⟩ := framed_marking dim hz lat rail
  have e : 2*(a:ℤ) = (M.d : ℤ) := by omega
  have h := test H hi M a n c (A.pull f) pos e af (marked_nonempty c) l r (j.pull f) (k.pull f)
  let := GriffithsVariation.holds
  let := HorizontalClosure.holds
  have hor := (GriffithsVariation.horizontal (Compatible.single M.toSnPair) r).tensor
    (HodgeSystem.Horizontal.powers 2 H Unit a)
  obtain ⟨D,g,p,u⟩ := AtBoundary.realize M c e h hor
  refine ⟨D,f.comp g,pt.comp p,?_⟩
  rw [HodgeSystem.pull_comp]
  simpa only [middleTwist,HodgeSystem.pull_tensor,HodgeSystem.tate,HodgeSystem.pull_powers] using u

theorem absolute_of_boundary (h : BoundaryRealization) : JSP001047 :=
  absolute_of_affine_seed (affine_seed_of_boundary h)

#print axioms affine_seed_of_boundary
#print axioms absolute_of_boundary
#check absolute_of_boundary
end AbsoluteHodge.Bridge.RankTest.Tate
