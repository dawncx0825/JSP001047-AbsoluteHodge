module

public import Bridge.ReadingFull
public import Bridge.OpenComplexCase

/-! # Absolute Hodge classes

The ground-field statement retains the original embedding and one common
denominator for the finite realizations. The complex statement uses the
actual base change of the scheme along each automorphism of ℂ. -/

public section
namespace AbsoluteHodge

open AlgebraicGeometry OAI.NumberTheory.Transcendence

theorem deligne : JSP001047 :=
  Bridge.Affine.Pencil.PencilModel.absolute_hodge_full

theorem deligne_complex (Y : SchFT ℂ) (sm : Smooth Y.π) (pr : IsProjective Y.π)
    (p : ℕ) (v : Betti (Cell.single Y) (2*(p:ℤ)) (AlgHom.id ℚ ℂ))
    (hv : Hodge Y p (AlgHom.id ℚ ℂ) v) :
    Bridge.ComplexCase.Absolute Y p v :=
  Bridge.ComplexCase.absolute Y p deligne sm pr v hv

#print axioms deligne
#print axioms deligne_complex
end AbsoluteHodge
