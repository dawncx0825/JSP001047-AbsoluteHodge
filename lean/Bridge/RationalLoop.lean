module
public import Bridge.RationalTarget

/-! It suffices to prove persistence on rational affine opens, using
ordinary loops at the one specified generic complex point. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge
open AlgebraicGeometry CategoryTheory Cardinal Polynomial
open OAI.NumberTheory.BirchSwinnertonDyer BSD Common Plate Sing ExtQ
open scoped Common.Analytic
open OAI.NumberTheory.Transcendence Groups MumfordTate

def RationalPersistence : Prop :=
  ∀ (n : ℕ) (f : Parameters n) (Z : QP (Localization.Away f)) (hZ : Z.Proj)
    (x : Localization.Away f →+* ℂ),
    Function.Injective (x.comp (algebraMap (Parameters n) (Localization.Away f))) →
    ∀ (p : ℕ) (z : (Z.B x ℚ).slice (2*(p:ℤ))),
      complexBetti z.val ∈ (Z.MH x).F p →
      ∀ γ : PathQ x x, complexBetti (hZ.woven.motionQ ℚ γ z.val) ∈ (Z.MH x).F p

set_option backward.isDefEq.respectTransparency false in
theorem slices_of_persistence (h : RationalPersistence) : RationalSlices := by
  intro n f Z hZ k K _ _ r t g u y hy p z hz γ
  let σ := Param.spec (punctured g) (t.comp r)
  let x := t.comp (y.1.comp u)
  have hi : Function.Injective (x.comp (algebraMap (Parameters n) (Localization.Away f))) :=
    t.injective.comp hy
  rw [inflateN_emb]
  have h' := h n f Z hZ x hi p z hz
  induction γ using Path.Homotopic.Quotient.ind with
  | mk γ => exact h' ((Path.Homotopic.Quotient.mk γ).push (σ.pre u).continuous_val)

theorem lifts_of_persistence (hmix : Geo.Mixed) (h : RationalPersistence) : HasLifts :=
  mixed_rational_lifts hmix (slices_of_persistence h)

end AbsoluteHodge.Bridge
