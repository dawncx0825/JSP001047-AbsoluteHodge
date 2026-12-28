module
public import Bridge.OrbitRealTubeSlice

/-! A product chart over a disk whose fixed part is a product over
the entire disk. This includes the singular central fiber. -/
@[expose] public noncomputable section
set_option maxHeartbeats 560000
namespace AbsoluteHodge.Bridge.Disk.Nearby
open OAI.NumberTheory.Transcendence MumfordTate.M Betti Betti.Support Set Topology

variable {X Z Y : Type} [TopologicalSpace X] [TopologicalSpace Z] [TopologicalSpace Y]
    {p : X → ℂ} {ρ : X → Z} {E : Set X} {V : ℂ → Set Z} {B : Set Z} {T U : Set ℂ}

abbrev coords (p : X → ℂ) (ρ : X → Z) (x : X) := (ρ x,p x)

structure Track (p : X → ℂ) (ρ : X → Z) (E : Set X) (V : ℂ → Set Z)
    (B : Set Z) (T : Set ℂ) : Prop where
  op : IsOpen (p ⁻¹' T)
  emb : IsEmbedding (fun x : p ⁻¹' T => coords p ρ x.val)
  hit (x) : p x ∈ T → ρ x ∈ V (p x)
  onto {w} : w ∈ T → ∀ b ∈ V w, ∃ x, ρ x = b ∧ p x = w
  cut (x) : p x ∈ T → (x ∈ E ↔ ρ x ∈ B)
  fixed (w) : w ∈ T → B ⊆ V w

namespace Track
variable (h : Track p ρ E V B T)
include h

theorem smaller (i : U ⊆ T) (o : IsOpen U) : Track p ρ E V B U where
  op := by
    have ct : Continuous (fun x : p ⁻¹' T => p x.val) := h.emb.continuous.snd
    have eq : p ⁻¹' U = Subtype.val '' ((fun x : p ⁻¹' T => p x.val) ⁻¹' U) :=
      Set.ext fun x => ⟨fun hx => ⟨⟨x,i hx⟩,hx,rfl⟩,by rintro ⟨y,hy,rfl⟩;exact hy⟩
    rw [eq]
    exact h.op.isOpenMap_subtype_val _ (o.preimage ct)
  emb := h.emb.comp (.inclusion (preimage_mono i))
  hit x hx := h.hit x (i hx)
  onto hw := h.onto (i hw)
  cut x hx := h.cut x (i hx)
  fixed w hw := h.fixed w (i hw)

theorem slice {g : Y → Z × ℂ} (i : U ⊆ T) (e : IsEmbedding g)
    (hit : ∀ y, (g y).1 ∈ V (g y).2 ∧ (g y).2 ∈ U)
    (onto : ∀ w ∈ U, ∀ b ∈ V w, ∃ y, g y = (b,w)) :
    Slice (p ⁻¹' U) (coords p ρ) g := by
  refine ⟨h.emb.comp (.inclusion (preimage_mono i)),e,?_⟩
  ext a;constructor
  · rintro ⟨y,rfl⟩
    obtain ⟨x,hx,px⟩ := h.onto (i (hit y).2) _ (hit y).1
    exact ⟨⟨x,show p x ∈ U from px.symm ▸ (hit y).2⟩,Prod.ext hx px⟩
  · rintro ⟨x,rfl⟩
    exact onto _ x.property _ (h.hit _ (i x.property))

theorem edge {w : ℂ} (hw : w ∈ U) (i : U ⊆ T) (cv : Convex ℝ U) (j : ℤ) :
    Function.Bijective (pullH ℚ (rim E (place hw p)) j) := by
  let u : U := ⟨w,hw⟩
  let f := coords p ρ
  let g : B × U → Z × ℂ := Prod.map Subtype.val Subtype.val
  let a : B → Z × ℂ := fun b => (b.val,w)
  have s : Slice ((p ⁻¹' U) ∩ E) f g := by
    refine ⟨h.emb.comp (.inclusion (inter_subset_left.trans (preimage_mono i))),
      IsEmbedding.subtypeVal.prodMap IsEmbedding.subtypeVal,?_⟩
    ext v; constructor
    · rintro ⟨⟨b,t⟩,rfl⟩
      obtain ⟨x,hx,px⟩ := h.onto (i t.property) b.val (h.fixed _ (i t.property) b.property)
      have k : p x ∈ U := px.symm ▸ t.property
      exact ⟨⟨x,k,(h.cut _ (i k)).mpr (hx.symm ▸ b.property)⟩,Prod.ext hx px⟩
    · rintro ⟨x,rfl⟩
      exact ⟨(⟨_,(h.cut _ (i x.property.1)).mp x.property.2⟩,⟨_,x.property.1⟩),rfl⟩
  have t : Slice (fiber p w ∩ E) f a := by
    refine ⟨h.emb.comp (.inclusion (inter_subset_left.trans (place (i hw) p))),
      IsEmbedding.of_comp (continuous_subtype_val.prodMk continuous_const)
        continuous_fst IsEmbedding.subtypeVal,?_⟩
    ext v;constructor
    · rintro ⟨b,rfl⟩
      obtain ⟨x,hx,px⟩ := h.onto (i hw) _ (h.fixed _ (i hw) b.property)
      exact ⟨⟨x,px,(h.cut _ (px.symm ▸ i hw)).mpr (hx.symm ▸ b.property)⟩,Prod.ext hx px⟩
    · rintro ⟨x,rfl⟩
      have px : p x.val = w := x.property.1
      exact ⟨⟨_,(h.cut _ (px.symm ▸ i hw)).mp x.property.2⟩,Prod.ext rfl px.symm⟩
  exact s.compare t _ (VanPacket.put B u) (fun _ => rfl) j
    (VanPacket.pullH_put_bijective ℚ _ u (Collapses.convex cv u))

end Track
end AbsoluteHodge.Bridge.Disk.Nearby
