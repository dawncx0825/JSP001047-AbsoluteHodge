module
public import Bridge.OrbitRealOnto
public import OAI.NumberTheory.Transcendence.MumfordTate.M.FamCultivation
public import OAI.NumberTheory.Transcendence.Geo.Proj.AmpleProper

/-! The center of a Trial is cut out by its transverse seed section.
The affine-complement condition follows from the finite frame map. -/
@[expose] public noncomputable section
set_option maxHeartbeats 850000
namespace AbsoluteHodge.Bridge.Disk.Ambient
open AlgebraicGeometry CategoryTheory Limits SFT Set
open OAI.NumberTheory.Transcendence MumfordTate.M Cultivation LineBundle
open Scheme.Hom

variable {F : Farm} {σ : Type} [Fintype σ] (A : Trial F σ) {I : F.X.X.IdealSheafData}

theorem affine_seed (hg : ∀ z, I.stalk z = Ideal.span {A.g z}) :
    IsAffineOpen I.support.compl := by
  have : IsFinite (prod.lift F.X.π A.x) := A.finite
  have : IsAffineHom (prod.snd : Sp ℚ ⨯ PSpace (Fin (F.r+2)) ⟶ _) :=
    MorphismProperty.of_isPullback (IsPullback.of_hasBinaryProduct' _ _) (by infer_instance)
  have : IsAffineHom A.x := by rw [← prod.lift_snd F.X.π A.x];infer_instance
  have : IsProper F.X.π := IsProjective.isProper _
  have h : IsHypersurface (F.X.closedImm I).hom A.g :=
    ⟨inferInstance,by rw [ker_closedImm]; exact hg⟩
  have ample : (bundle A.x).IsAmple :=
    ((PSpace.isAmple_O1 _).pow (by omega : 0 < F.r+2)).pull_affine A.x
  rw [← F.X.ker_closedImm I,h.compl]
  exact ample.isAffineOpen F.X.π A.reg_g

theorem central_square (hg : ∀ z, I.stalk z = Ideal.span {A.g z}) :
    ∃ (u : Sp ℚ ⟶ P σ) (p : (F.X.closedSub I).X ⟶ A.S.X),
      p ≫ A.p = (F.X.closedImm I).hom ∧ IsPullback p (F.X.closedSub I).π A.f u := by
  obtain ⟨u,hs,ht⟩ := P.exists_map' (σ := σ) (𝟙 (Sp ℚ))
    (fun _ => (Sp ℚ).regOn_zero _) ((Sp ℚ).regOn_zero _)
  let l := prod.lift (𝟙 F.X.X) (F.X.π ≫ u)
  have raw : l.rawMap (A.toSeed.equation prod.fst prod.snd P.s (P.t σ)) = A.g := by
    rw [Seed.equation,Seed.rawMap_eqn]
    simp only [← RingHom.comp_apply,← comp_rawMap,l,prod.lift_fst,prod.lift_snd,
      map_one]
    simp [Seed.eqn,comp_rawMap,id_rawMap,hs,ht]
  have h : IsHypersurface (F.X.closedImm I).hom A.g :=
    ⟨inferInstance,by rw [ker_closedImm]; exact hg⟩
  obtain ⟨p,hp⟩ := A.equation.exists_pullback (a := l) (raw.symm ▸ h)
  have bot : IsPullback l F.X.π prod.snd u := by
    refine .mk' (prod.lift_snd ..) ?_ ?_
    · intro _ _ _ e _
      simpa [l] using e =≫ prod.fst
    · intro D a b e
      exact ⟨a ≫ prod.fst,prod.hom_ext (by simp [l])
        (by simp only [Category.assoc,l,prod.lift_snd,e]; rw [← Category.assoc,
          ← Category.assoc, Subsingleton.elim ((a ≫ prod.fst) ≫ F.X.π) b]),Subsingleton.elim ..⟩
  refine ⟨u,p,?_,?_⟩
  · simpa [l] using hp.w =≫ prod.fst
  · simpa only [Hom.over,prod.lift_snd] using hp.paste_vert bot

end AbsoluteHodge.Bridge.Disk.Ambient
