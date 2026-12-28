module

public import Bridge.ReadingSolution

/-! # MathDB 370916 · Deligne's absolute Hodge conjecture

The problem is stated for smooth projective complex varieties. For every
automorphism of ℂ the same rational Hodge class on the base-changed scheme
realizes the transported de Rham and finite étale classes. See
Bridge.OpenComplexCase for the definition of Absolute.
-/

public section
namespace Submission

open AlgebraicGeometry OAI.NumberTheory.Transcendence AbsoluteHodge

theorem solution (Y : SchFT ℂ) (sm : Smooth Y.π) (pr : IsProjective Y.π)
    (p : ℕ) (v : Betti (Cell.single Y) (2 * (p : ℤ)) (AlgHom.id ℚ ℂ))
    (hv : Hodge Y p (AlgHom.id ℚ ℂ) v) :
    AbsoluteHodge.Bridge.ComplexCase.Absolute Y p v :=
  AbsoluteHodge.deligne_complex Y sm pr p v hv

theorem ground_field : AbsoluteHodge.JSP001047 :=
  AbsoluteHodge.deligne

#print axioms solution
#print axioms ground_field
end Submission
