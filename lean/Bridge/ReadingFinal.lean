module
public import Bridge.ReadingCenter
public import Bridge.DyadicFinal
public import Bridge.KernelActions

/-! The arithmetic compatibility on the actual tube and the remaining
Hodge-theoretic endpoint. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.Affine.Pencil
open AlgebraicGeometry CategoryTheory Matrix Module
open OAI.NumberTheory.Transcendence IteratedPeriods
open PeriodBounds MarkedSystems GeometricFamilies Cell Betti Reading
set_option maxHeartbeats 2200000
set_option synthInstance.maxSize 4096
attribute [local instance] AnRegular.assembled Poincare.assembled ArtinKit.assembled
variable {W : Hall} {I : Type} [Fintype I] [DecidableEq I] {i : ℤ}
    (M : AffineCompactification W.A) (b : Marking W I (single M.U) i)
    (e : i = (M.d : ℤ))
local notation "F₀" => overMark M W.zero
open RankTest RankTest.Tate
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 3500000

theorem arithmetic : Kernel.ArithmeticComparison := by
  intro H _ L a n hn c R _ hd _ _ _ hr _ _ A _ _ N
  have h : ∀ (i : ℤ) (hi : i = (L.d:ℤ)) (u : Marking H (Fin n) (single L.U) i),
      u.DefinesRail R → Kernel.FrequentlyOnTube hi A N
        (Kernel.Ar u hi A (middleTwist R a)) := by
    intro i hi u r
    subst i
    exact Kernel.ar_of_full u rfl A (middleTwist R a) (N := N)
      (A.full_ar u (middleTwist R a) N (central_arithmetic L hd u R r A))
  exact h _ hd c hr

theorem absolute_of_limit (limit : Kernel.LimitComparison) : JSP001047 :=
  Kernel.absolute_of_ar_limit arithmetic limit

#print axioms arithmetic
#print axioms absolute_of_limit
end AbsoluteHodge.Bridge.Affine.Pencil
