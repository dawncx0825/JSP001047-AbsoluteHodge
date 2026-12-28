module
public import Bridge.KernelClock
/-! Every finite parameter except the sentinel has exactly its
original algebraic fiber, with its topology. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.Affine.Pencil.Kernel
open AlgebraicGeometry CategoryTheory Limits Set Topology Polynomial Scheme.Hom Scheme.pt
open OAI.NumberTheory.Transcendence Betti Betti.Support Disk.Nearby
set_option maxHeartbeats 1200000
variable {K : Type} [Field K] (s : K →+* ℂ) {Y : SchFT K[X]} {W : SchFT K}
    (a : forget Y ⟶ W) [IsOpenImmersion a.hom] (z : ℂ)

def insertAt (x : Y.pt (point s z)) : (forget Y).pt (Sp.pt s) := by
  refine ⟨x.val,?_⟩
  change (Sp.map (Polynomial.C : K →+* K[X])).pt (Y.π.pt x.val) = _
  rw [x.property,point,Sp.map_pt,Sp.toRingHom_pt]
  exact congrArg Sp.pt (RingHom.ext fun r => eval₂_C _ _)

theorem insert_emb : IsEmbedding (insertAt s (Y := Y) z) :=
  IsEmbedding.of_comp (continuous_subtype_val.subtype_mk _)
    continuous_subtype_val IsEmbedding.subtypeVal

theorem tick_insert (x : Y.pt (point s z)) : clock s a (a.an (Sp.pt s) (insertAt s z x)) = z := by
  rw [clock_an]
  change (Y.π.pt x.val).toRingHom X = _
  rw [x.property,point,Sp.toRingHom_pt,coe_eval₂RingHom,eval₂_X]

theorem fiber_image (ne : z ≠ 1) :
    range (a.an (Sp.pt s) ∘ insertAt s z) = Disk.Nearby.fiber (clock s a) z := by
  ext x
  constructor
  · rintro ⟨v,rfl⟩
    exact tick_insert s a z v
  · intro (h : clock s a x = z)
    obtain ⟨y,rfl⟩ := inside s a (fun e => ne (h.symm.trans e))
    rw [clock_an] at h
    have hy : Y.π.pt y.val = point s z := (read_param s y).trans (congrArg (point s) h)
    exact ⟨⟨y.val,hy⟩,rfl⟩

theorem fiber_closed [IsProper Y.π] (ne : z ≠ 1) :
    IsClosed (Disk.Nearby.fiber (clock s a) z) := by
  have : CompactSpace (Y.pt (point s z)) := Y.π.compactSpace_an _
  rw [← fiber_image s a z ne]
  exact (isCompact_range ((a.an _).continuous.comp (insert_emb s z).continuous)).isClosed

theorem fiber_slice (ne : z ≠ 1) : Disk.Nearby.Slice (Disk.Nearby.fiber (clock s a) z) id
    (a.an (Sp.pt s) ∘ insertAt s z) := by
  refine ⟨.subtypeVal,(a.isOpenEmbedding_an _).isEmbedding.comp (insert_emb s z),?_⟩
  rw [fiber_image s a z ne]
  exact Set.ext fun x => ⟨fun h => ⟨⟨x,h⟩,rfl⟩,by rintro ⟨v,rfl⟩;exact v.property⟩

#print axioms fiber_slice
end AbsoluteHodge.Bridge.Affine.Pencil.Kernel
