module

public import Geometry.Along

/-! Reduction to a geometric Hodge lift and the assertion over the algebraic numbers.
The maps in the lifting hypothesis are morphisms of schemes. No period or étale
compatibility is part of the lifting hypothesis. -/

@[expose] public section

namespace AbsoluteHodge

open AlgebraicGeometry CategoryTheory OAI.NumberTheory.Transcendence Cardinal

def AlgebraicCase : Prop :=
  ∀ (X : SchFT qbar), Smooth X.π → IsProjective X.π →
    ∀ (p : ℕ) (i : qbar →ₐ[ℚ] ℂ) (v : Betti (Cell.single X) (2 * (p : ℤ)) i),
      Hodge X p i v → Paired (Cell.single X) (2 * (p : ℤ)) p (Hodge X p) i v

def HasLifts : Prop :=
  ∀ (k : Type) [Field k] [CharZero k] [IsAlgClosed k] [Algebra ℚ k],
    Algebra.trdeg ℚ k < ℵ₀ →
    ∀ (Y : SchFT k), Smooth Y.π → IsProjective Y.π →
    ∀ (p : ℕ) (i : k →ₐ[ℚ] ℂ) (v : Betti (Cell.single Y) (2 * (p : ℤ)) i),
      Hodge Y p i v →
        ∃ (X : SchFT qbar), Smooth X.π ∧ IsProjective X.π ∧
        ∃ (u : qbar →ₐ[ℚ] k) (g : Y.X ⟶ X.X)
          (hg : g ≫ X.π = Y.π ≫ Sp.map u.toRingHom)
          (w : Betti (Cell.single X) (2 * (p : ℤ)) (i.comp u)),
          Hodge X p (i.comp u) w ∧
          restrictB (u := u) (Cell.Along.single _ g hg) p i w = v

theorem algebraic_case_of_target (h : JSP001047) : AlgebraicCase :=
  h qbar ((trdeg_eq_zero_iff.mpr inferInstance).trans_lt aleph0_pos)

theorem of_lifts [ArtinKit] [Geo.Comparison] (hl : HasLifts)
    (h : AlgebraicCase) : JSP001047 := by
  intro k _ _ _ _ ht Y hs hp p i v hv
  obtain ⟨X,hX,hP,u,g,hg,w,hw,rfl⟩ := hl k ht Y hs hp p i v hv
  exact paired_restrict (u := u) (Cell.Along.single _ g hg) p ht i w hv
    (h X hX hP p (i.comp u) w hw)

theorem target_iff_algebraic [ArtinKit] [Geo.Comparison] (hl : HasLifts) :
    JSP001047 ↔ AlgebraicCase :=
  ⟨algebraic_case_of_target, of_lifts hl⟩

end AbsoluteHodge
