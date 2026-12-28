module
public import OAI.NumberTheory.Transcendence.Geo.Affine.Jouanolou
public import OAI.NumberTheory.Transcendence.Geo.Betti.PullH
import OAI.NumberTheory.Transcendence.Geo.Smooth.Criterion
import OAI.NumberTheory.Transcendence.Geo.Proj.Jouanolou
import OAI.NumberTheory.Transcendence.Geo.SA.Scheme
import OAI.NumberTheory.Transcendence.Geo.SA.Topology

/-! Relative Jouanolou replacement. Choose the scheme morphism before
the complex base point, using the bundle argument of OpenAI/math
Geo/Affine/WeakOfStrong.lean and Geo/Affine/Jouanolou.lean. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.Affine
open AlgebraicGeometry CategoryTheory
open OAI.NumberTheory.Transcendence Betti SFT

variable {S : Scheme.{0}} [IsAffine S] [IsNoetherian S]
    (X : SFT S) [Smooth X.π] [IsQuasiProjective X.π]

theorem relative :
    ∃ (A : SFT S) (f : A ⟶ X), IsAffine A.X ∧ Smooth A.π ∧
      f.hom.LocallyAffineSpace ∧
      (∀ a, X.π.rdim (f.hom a) ≤ A.π.rdim a) ∧
      ∀ s : S.pt ℂ, (PathConnectedSpace (X.pt s) → PathConnectedSpace (A.pt s)) ∧
        (∃ σ : C(X.pt s, A.pt s), ∀ x, f.an s (σ x) = x) ∧
        ∀ i, Function.Injective (pullH ℚ (f.an s) i) := by
  obtain ⟨_,h⟩ := IsQuasiProjective.exists_isAmple X.π
  obtain ⟨A,p,n,aff,sm,triv⟩ := h.jouanolou
  have b : p.LocallyAffineSpace := fun x => by
    obtain ⟨U,hU,e⟩ := triv x
    exact ⟨U,hU,n,e⟩
  have : IsSFT (p ≫ X.π) := {}
  let B : SFT S := ⟨A,p ≫ X.π⟩
  let q : B ⟶ X := ⟨p,rfl⟩
  refine ⟨B,q,aff,show Smooth (p ≫ X.π) from inferInstance,b,?_,?_⟩
  · intro a
    change X.π.rdim (p a) ≤ (p ≫ X.π).rdim a
    rw [Scheme.Hom.rdim_comp]
    exact Nat.le_add_left ..
  intro s
  have soft : SoftMap (q.pt (s := s)) :=
    b.soft_pt.restrict (p := fun x => X.π.pt x = s)
      (q := fun y => (p ≫ X.π).pt y = s)
      (fun y => by rw [Scheme.pt.pt_comp])
  have := Geo.SASpace.metrizable Set.univ (X.pt s)
  obtain ⟨σ,e⟩ := soft.section_exists
  refine ⟨fun _ => soft.pathConnectedSpace,⟨σ,e⟩,fun i => ?_⟩
  apply Function.LeftInverse.injective (g := pullH ℚ σ i)
  intro v
  rw [← pullH_comp_apply,show (q.an s).comp σ = ContinuousMap.id _ from
    ContinuousMap.ext e,pullH_id]
  rfl

#print axioms relative
end AbsoluteHodge.Bridge.Affine
