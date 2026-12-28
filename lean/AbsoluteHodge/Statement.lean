module

public import AbsoluteHodge.GeometricDescent
public import OAI.NumberTheory.Transcendence.Geo.Deligne.Hodge

/-! # Proposed target for JSP-001047

This is a statement and a reduction. No proof of the conjugate assertion
for all smooth projective schemes is assumed in the definition of the target.
-/

@[expose] public section
namespace AbsoluteHodge

open AlgebraicGeometry OAI.NumberTheory.Transcendence Cardinal

def Hodge {k : Type} [Field k] [Algebra ℚ k] (Y : SchFT k) (p : ℕ)
    (s : k →ₐ[ℚ] ℂ) (v : Betti (Cell.single Y) (2 * (p : ℤ)) s) : Prop :=
  (Cell.single Y).castB (Sp.pt s.toRingHom) (2 * (p : ℤ)) ℚ ℂ v ∈
    (Cell.single Y).F s.toRingHom (2 * (p : ℤ)) p

def JSP001047 : Prop :=
  ∀ (k : Type) [Field k] [CharZero k] [IsAlgClosed k] [Algebra ℚ k],
    Algebra.trdeg ℚ k < ℵ₀ →
    ∀ (Y : SchFT k), Smooth Y.π → IsProjective Y.π →
    ∀ (p : ℕ) (i : k →ₐ[ℚ] ℂ) (v : Betti (Cell.single Y) (2 * (p : ℤ)) i),
      Hodge Y p i v → Paired (Cell.single Y) (2 * (p : ℤ)) p (Hodge Y p) i v

def ConjugateAssertion : Prop :=
  ∀ (k : Type) [Field k] [CharZero k] [IsAlgClosed k] [Algebra ℚ k],
    Algebra.trdeg ℚ k < ℵ₀ →
    ∀ (Y : SchFT k), Smooth Y.π → IsProjective Y.π →
    ∀ (p : ℕ) (i : k →ₐ[ℚ] ℂ) (v : Betti (Cell.single Y) (2 * (p : ℤ)) i),
      Hodge Y p i v → Conjugates (Cell.single Y) (2 * (p : ℤ)) p (Hodge Y p) i v

theorem target_iff [ArtinKit] [Cell.Frames.PeriodBC] :
    JSP001047 ↔ ConjugateAssertion := by
  constructor
  · intro h k _ _ _ _ ht Y hs hp p i v hv
    exact (paired_iff_conjugates _ _ _ ht _ _ _).mp (h k ht Y hs hp p i v hv)
  · intro h k _ _ _ _ ht Y hs hp p i v hv
    exact (paired_iff_conjugates _ _ _ ht _ _ _).mpr (h k ht Y hs hp p i v hv)

end AbsoluteHodge
