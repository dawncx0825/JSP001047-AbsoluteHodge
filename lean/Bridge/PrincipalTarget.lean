module
public import Bridge.RationalIsolation
public import Bridge.NumberTarget

/-! Full reduction of the original statement to geometric realization
of the marked variation and arithmetic isolation on rational slices. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge
open OAI.NumberTheory.BirchSwinnertonDyer BSD Common Plate Sing
open OAI.NumberTheory.Transcendence MumfordTate.Spec MumfordTate.Spec.Patch Curves
open Disk ObsGeom
open scoped Common.Analytic

def PrincipalFrames : Prop :=
  ∀ (n : ℕ) (f : Parameters n) (Z : QP (Localization.Away f)) (h : Z.Proj)
    (a : domainQ f) (p : ℕ),
    ∃ (I : Type) (_ : Fintype I) (_ : DecidableEq I)
      (e : (Z.B (principalMap f a) ℂ).slice (2*(p:ℤ)) ≃ₗ[ℂ] (I → ℂ))
      (X : Obs a I),
      X.F = flags h (principalMap f) (2*(p:ℤ)) (a := a) e p ∧
      (∀ v : I → ℂ, (∀ i, ∃ m : ℤ, (m:ℂ) = v i) →
        ∃ w : (Z.B (principalMap f a) ℚ).slice (2*(p:ℤ)), e (scalarBetti (T := Z) w) = v) ∧
      ∀ w : (Z.B (principalMap f a) ℚ).slice (2*(p:ℤ)),
        ∀ j, ∃ q : ℚ, ↑q = e (scalarBetti (T := Z) w) j

def PrincipalIsolation : Prop :=
  ∀ (n : ℕ) (f : Parameters n) (Z : QP (Localization.Away f)) (h : Z.Proj), SliceIsolation h

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 950000 in
theorem persistence_of_principal (fr : PrincipalFrames) (iso : PrincipalIsolation) :
    RationalPersistence := by
  intro n f Z h x hx p z hz γ
  obtain ⟨a,rfl⟩ := (principalPoints f).surjective x
  have ha := principal_independent f _ hx
  rw [Homeomorph.symm_apply_apply] at ha
  obtain ⟨I,_,_,e,X,he,hi,hq⟩ := fr n f Z h a p
  exact chosen_loop h (p := p) ha z hz e X he (hq z)
    (isolated_of_rational h e X he (iso n f Z h) hi) γ

theorem principal_lifts (fr : PrincipalFrames) (iso : PrincipalIsolation) : HasLifts :=
  lifts_of_persistence Geo.Mixed.assembled (persistence_of_principal fr iso)

theorem absolute_of_principal (fr : PrincipalFrames) (iso : PrincipalIsolation) : JSP001047 :=
  absolute_of_lifts (principal_lifts fr iso)

end AbsoluteHodge.Bridge
