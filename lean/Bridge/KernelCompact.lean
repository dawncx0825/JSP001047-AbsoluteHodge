module
public import Bridge.KernelCentral
public import OAI.NumberTheory.Transcendence.Geo.Proj.Projective
public import OAI.NumberTheory.Transcendence.Geo.Ideal.Map
public import OAI.NumberTheory.Transcendence.Deep.ProjectiveLine.Line
/-! A proper ambient for the moving hypersurface by schematic closure
along the parameter line. No resolution of the central fiber is used. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.Affine.Pencil.Kernel
open AlgebraicGeometry CategoryTheory Limits Filter Set
open OAI.NumberTheory.Transcendence IteratedPeriods
open Scheme.Hom LineBundle Scheme.IdealSheafData Scheme.pt IsLocalRing
open Polynomial SFT
set_option maxHeartbeats 2000000
variable {K : Type} [Field K] {Y : SchFT K}

theorem close_along {X B Z : SchFT K} (i : B ⟶ X) (h : X ⟶ Z)
    [IsClosedImmersion i.hom] [IsOpenImmersion h.hom] [IsProper Z.π] :
    ∃ (W : SchFT K) (a : B ⟶ W), IsProper W.π ∧ IsOpenImmersion a.hom := by
  let J := (i.hom ≫ h.hom).ker
  let b := Z.closedImm J
  obtain ⟨k,hk⟩ : ∃ k, k ≫ b.hom = i.hom ≫ h.hom :=
    ⟨_,IsClosedImmersion.lift_fac _ _ (by rw [show b.hom.ker = J from Z.ker_closedImm J])⟩
  have pb : IsPullback i.hom k h.hom b.hom := by
    refine isPullback_of_isClosedImmersion _ _ _ _ hk.symm ?_
    rw [show b.hom.ker = J from Z.ker_closedImm J];unfold J;rw [ker_comp,Scheme.IdealSheafData.comap_map]
  have pr : IsProper (Z.closedSub J).π := by rw [← b.over];infer_instance
  refine ⟨_,⟨k,?_⟩,pr,MorphismProperty.of_isPullback pb inferInstance⟩
  rw [← b.over,← Category.assoc,hk,Category.assoc,h.over,i.over]

instance line_sft (K : Type) [Field K] : IsSFT (line K) := (SFT.aff K K[X]).sft

abbrev forget (X : SchFT K[X]) : SchFT K := ⟨_,X.π ≫ line K⟩

theorem compactify [IsProjective Y.π] (I : (family Y).X.IdealSheafData) :
    ∃ (W : SchFT K) (a : forget (total I) ⟶ W), IsProper W.π ∧ IsOpenImmersion a.hom := by
  let f := ProjectiveLine.π (Sp K)
  let g := ProjectiveLine.ofPoly K 0
  have eg : g ≫ f = line K := ProjectiveLine.ofPoly_π ..
  let p := (Y.cart f).pb
  have e : projY Y ≫ Y.π = ((family Y).π ≫ g) ≫ f := by
    rw [Category.assoc,eg]
    exact (Y.cart (Sp.map (C : K →+* K[X]))).pb.w
  let l := p.lift _ _ e
  have ef : l ≫ (Y.cart f).hom = projY Y := p.lift_fst ..
  have es : l ≫ (Y.baseChange f).π = (family Y).π ≫ g := p.lift_snd ..
  have pb : IsPullback l (family Y).π (Y.baseChange f).π g := by
    refine IsPullback.of_right ?_ es p
    rw [ef,eg]
    exact (Y.cart (Sp.map (C : K →+* K[X]))).pb
  have : IsProjective f := by unfold f;infer_instance
  have : IsProjective (Y.baseChange f).π := IsProjective.of_isPullback p inferInstance
  have : IsProper ((Y.baseChange f).π ≫ f) := IsProjective.isProper _
  have : IsSFT ((Y.baseChange f).π ≫ f) := {}
  let Z : SchFT K := ⟨_,(Y.baseChange f).π ≫ f⟩
  have : IsProper Z.π := by unfold Z;assumption
  let h : forget (family Y) ⟶ Z := ⟨l,by
    change l ≫ (Y.baseChange f).π ≫ f = (family Y).π ≫ line K
    rw [← Category.assoc,es,Category.assoc,eg]⟩
  have : IsOpenImmersion g := by unfold g;infer_instance
  have : IsOpenImmersion h.hom := MorphismProperty.of_isPullback pb.flip inferInstance
  let i : forget (total I) ⟶ forget (family Y) := ⟨incl I,by
    change incl I ≫ (family Y).π ≫ line K = (total I).π ≫ line K
    rw [← Category.assoc]
    exact ((family Y).closedImm I).over =≫ line K⟩
  have : IsClosedImmersion i.hom := by change IsClosedImmersion (incl I);infer_instance
  exact close_along i h

#print axioms compactify
end AbsoluteHodge.Bridge.Affine.Pencil.Kernel
