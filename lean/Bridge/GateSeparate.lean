module
public import Bridge.GatePath
public import Bridge.OrbitRealTransverse
@[expose] public noncomputable section
set_option maxHeartbeats 1800000
namespace AbsoluteHodge.Bridge.Affine.Pencil.Gate
open AlgebraicGeometry CategoryTheory Limits SFT Set Scheme.IdealSheafData Filter
open OAI.NumberTheory.Transcendence MumfordTate.M WeakLefschetz IteratedPeriods
open Disk.Layers

open Betti
attribute [local instance] AnRegular.assembled Poincare.assembled
variable {R : Type} [CommRing R] [Algebra ℚ R] [IsNoetherianRing R]
    {X Y Z W P : SchFT R} [Smooth Y.π] [Smooth Z.π] [IsProper Z.π]
    [Smooth W.π] [Smooth P.π] {a : ℕ}
    (s : (Sp R).pt ℂ) [Nonempty (P.pt s)]
    (z : Z ⟶ X) (w : W ⟶ X) [IsClosedImmersion w.hom]
    (u : P ⟶ Z) (v : P ⟶ W) (pb : IsPullback u v z w)
    (c : Y ⟶ Pencil.extendX X) [IsClosedImmersion c.hom]
    (i j : Z ⟶ Y) (k : W ⟶ Y)
    (hi : i ≫ c = z ≫ levelOne X) (hj : j ≫ c = z ≫ levelTwo X)
    (hk : k ≫ c = w ≫ levelOne X)

include pb hi hj hk in
theorem distinguish (dy : ∀ x, Y.π.rdim x = a+a)
    (dz : ∀ x, Z.π.rdim x = a) (dw : ∀ x, W.π.rdim x = a) (dp : ∀ x, P.π.rdim x = 0)
    {n : ℤ} (e : n = 2*(a:ℤ)) :
    ((c.an s).comp (i.an s)).Homotopic ((c.an s).comp (j.an s)) ∧
    pullH ℚ (i.an s) n ≠ pullH ℚ (j.an s) n := by
  have := mono_of_hom c
  have := mono_of_hom (levelOne X)
  have p := inside pb hi hk
  have dis := outside (sep X.X) hj hk
  have : IsClosedImmersion (k.hom ≫ c.hom) := by
    change IsClosedImmersion (k ≫ c).hom
    rw [hk,SFT.comp_hom];infer_instance
  have : IsClosedImmersion k.hom := IsClosedImmersion.of_comp _ c.hom
  have : IsClosedImmersion u.hom :=
    MorphismProperty.of_isPullback (SFT.isPullback_hom p).flip inferInstance
  obtain ⟨x,hx⟩ := Disk.FiniteSupport.algebraic s i j k u v p dis dy dz dw dp e
  refine ⟨?_,fun eq => hx (DFunLike.congr_fun eq x)⟩
  rw [← comp_an,← comp_an,hi,hj,comp_an,comp_an]
  exact (levels_join X s).comp (ContinuousMap.Homotopic.refl _)

#print axioms distinguish
end AbsoluteHodge.Bridge.Affine.Pencil.Gate
