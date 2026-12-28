module
public import Bridge.KernelChange
public import Bridge.KernelBig
/-! Descent of the specialization statement to its original
coefficient ring. Only the comparison on the central fiber
needs to be a homeomorphism. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.Affine.Pencil.Kernel
open AlgebraicGeometry CategoryTheory Limits Set Filter Topology Polynomial Scheme.Hom Scheme.pt
open OAI.NumberTheory.Transcendence Betti Betti.Support Disk.Nearby
open Scheme.IdealSheafData LineBundle
set_option maxHeartbeats 1300000

variable {R : Type} [CommRing R] (s : R →+* ℂ) (Y : SchFT R)
    (I : (family Y).X.IdealSheafData) {Z : SchFT ℂ}
    {f : (family Z).X ⟶ (family Y).X}
    (sq : IsPullback f (family Z).π (family Y).π (Sp.map (mapRingHom s)))
local notation "i₀" => RingHom.id ℂ

theorem descend {d : ℕ} (h : Reads (i₀) Z (I.comap f) d)
    (p : IsPullback f (family Z).π (family Y).π (Sp.map (mapRingHom s))) : Reads s Y I d := by
  intro U hu
  obtain ⟨z,hz,nz,k⟩ := h U hu
  have h₀ : (0:ℂ) ∈ U := mem_of_mem_nhds hu
  have mem (x : (family Z).X.pt ℂ) :
      (f.pt x).support ∈ I.support ↔ x.support ∈ (I.comap f).support := by
    rw [support_pt,support_comap]; rfl
  have eq (x : (family Z).X.pt ℂ) (t : ℂ) (e : (family Z).π.pt x = atTime (i₀) t) :
      (family Y).π.pt (f.pt x) = atTime s t := by
    rw [p.pt_comm,e,changed_point]
  let g : C(area (i₀) Z (I.comap f) U,area s Y I U) :=
    ⟨fun x => ⟨f.pt x.val,(mem x.val).mpr x.property.1,by
      obtain ⟨t,ht,et⟩ := x.property.2
      exact ⟨t,ht,eq _ _ et⟩⟩,(f.continuous_pt.comp continuous_subtype_val).subtype_mk _⟩
  let m (t : ℂ) : C(level (i₀) Z (I.comap f) t,level s Y I t) :=
    ⟨fun x => ⟨f.pt x.val,(mem x.val).mpr x.property.1,eq _ _ x.property.2⟩,
      (f.continuous_pt.comp continuous_subtype_val).subtype_mk _⟩
  have comm {t : ℂ} (ht : t ∈ U) :
      g.comp (stage (i₀) Z (I.comap f) ht) = (stage s Y I ht).comp (m t) := rfl
  have hm : IsHomeomorph (m 0) := by
    let e := p.anHomeomorph (changed_point s 0)
    let l : level (i₀) Z (I.comap f) 0 → (family Z).pt (atTime (i₀) 0) :=
      fun x => ⟨_,x.property.2⟩
    have le : IsEmbedding l := IsEmbedding.of_comp (continuous_subtype_val.subtype_mk _)
      continuous_subtype_val IsEmbedding.subtypeVal
    have ef : IsEmbedding (fun x : level (i₀) Z (I.comap f) 0 => f.pt x.val) := by
      exact (show IsEmbedding (fun y : (family Y).pt (atTime s 0) => y.val) from .subtypeVal).comp (e.isEmbedding.comp le)
    refine isHomeomorph_iff_isEmbedding_surjective.mpr
      ⟨IsEmbedding.of_comp (m 0).continuous continuous_subtype_val
        ef,fun y => ?_⟩
    obtain ⟨x,hx⟩ := e.surjective ⟨y.val,y.property.2⟩
    have he : f.pt x.val = y.val := congrArg Subtype.val hx
    exact ⟨⟨x.val,(mem _).mp (by rw [he]; exact y.property.1),x.property⟩,Subtype.ext he⟩
  refine ⟨z,hz,nz,fun _ _ c hc => ?_⟩
  apply (pullH_bijective ℚ _ hm d).injective
  rw [map_zero,← pullH_comp_apply,← comm h₀,pullH_comp_apply]
  apply k hz h₀
  rw [← pullH_comp_apply,comm hz,pullH_comp_apply,hc,map_zero]

#print axioms descend
end AbsoluteHodge.Bridge.Affine.Pencil.Kernel
