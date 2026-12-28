module
public import Bridge.OrbitRealSlopeOrdinary
public import OAI.NumberTheory.Transcendence.Geo.Proj.Projective
public import OAI.NumberTheory.Transcendence.Geo.Ideal.Map
public import OAI.NumberTheory.Transcendence.Deep.ProjectiveLine.Line

/-! Schematic closure over the projective parameter line. We retain
the naive central fiber unchanged and need no resolution. -/
@[expose] public noncomputable section
set_option maxHeartbeats 720000
namespace AbsoluteHodge.Bridge.Disk.Ambient.Centered
open AlgebraicGeometry CategoryTheory Limits Set Polynomial Scheme.Hom Scheme.pt IsLocalRing
open OAI.NumberTheory.Transcendence MumfordTate.M Cultivation Betti LineBundle
open Scheme.IdealSheafData SFT

variable {F : Farm} {σ : Type} [Fintype σ] (A : Trial F σ)
    (c : Bubble σ)

theorem close_along {X Y Z : SchFT ℚ} (i : Y ⟶ X) (h : X ⟶ Z)
    [IsClosedImmersion i.hom] [IsOpenImmersion h.hom] [IsProper Z.π] :
    ∃ (W : SchFT ℚ) (a : Y ⟶ W), IsProper W.π ∧ IsOpenImmersion a.hom := by
  let J := (i.hom ≫ h.hom).ker
  let b := Z.closedImm J
  obtain ⟨k,hk⟩ : ∃ k, k ≫ b.hom = i.hom ≫ h.hom :=
    ⟨_,IsClosedImmersion.lift_fac _ _ (by rw [show b.hom.ker = J from Z.ker_closedImm J])⟩
  have pb : IsPullback i.hom k h.hom b.hom := by
    refine isPullback_of_isClosedImmersion _ _ _ _ hk.symm ?_
    rw [show b.hom.ker = J from Z.ker_closedImm J];unfold J;rw [ker_comp,comap_map]
  have pr : IsProper (Z.closedSub J).π := by rw [← b.over];infer_instance
  exact ⟨_,⟨k,Subsingleton.elim ..⟩,pr,MorphismProperty.of_isPullback pb inferInstance⟩

instance stage_sft (F : Farm) : IsSFT (stage F) := by
  have : IsSFT (prod.snd : Cusp.Space F.X ⟶ _) :=
    MorphismProperty.of_isPullback (Sp.isPullback_rat F.X.π line) inferInstance
  have : IsSFT line := (SFT.aff ℚ ℚ[X]).sft
  unfold stage
  infer_instance

abbrev chart (F : Farm) : SchFT ℚ := ⟨_,stage F⟩

theorem closed_chart :
    ∃ (Y : SchFT ℚ) (i : Y ⟶ chart F) (W : SchFT ℚ) (a : Y ⟶ W),
      i.hom.IsHypersurface (naive A c) ∧ IsProper W.π ∧ IsOpenImmersion a.hom := by
  obtain ⟨Y,i,hi⟩ := (chart F).exists_isHypersurface (naive_reg A c)
  let f := ProjectiveLine.π (Sp ℚ)
  have : IsProjective (prod.snd : F.X.X ⨯ ProjectiveLine (Sp ℚ) ⟶ _) :=
    MorphismProperty.of_isPullback (Sp.isPullback_rat F.X.π f) inferInstance
  have : IsProjective f := by unfold f;infer_instance
  have : IsProper ((prod.snd : F.X.X ⨯ ProjectiveLine (Sp ℚ) ⟶ _) ≫ f) :=
    IsProjective.isProper _
  have : IsSFT ((prod.snd : F.X.X ⨯ ProjectiveLine (Sp ℚ) ⟶ _) ≫ f) := {}
  let Z : SchFT ℚ := ⟨_,(prod.snd : F.X.X ⨯ ProjectiveLine (Sp ℚ) ⟶ _) ≫ f⟩
  let h : chart F ⟶ Z := ⟨prod.map (𝟙 F.X.X) (ProjectiveLine.ofPoly ℚ 0),Subsingleton.elim ..⟩
  have : IsProper Z.π := by unfold Z;assumption
  have := hi.closed
  have : IsOpenImmersion h.hom :=
    MorphismProperty.of_isPullback (Trial.square_prod_snd (ProjectiveLine.ofPoly ℚ 0) F.X.X).flip
      inferInstance
  obtain ⟨W,a,pr,op⟩ := close_along i h
  exact ⟨_,i,_,a,hi,pr,op⟩

end AbsoluteHodge.Bridge.Disk.Ambient.Centered
