module
public import Bridge.KernelClock
public import OAI.NumberTheory.Transcendence.Geo.An.Proper
/-! The two restriction isomorphisms over convex caps. The full
hypersurface uses relative smoothness, its moving closed part uses a
separate system of local moves on the ambient. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.Affine.Pencil.Kernel
open AlgebraicGeometry CategoryTheory Limits Set Topology Polynomial Scheme.Hom Scheme.pt
open OAI.NumberTheory.Transcendence Betti Betti.Support Disk.Nearby
set_option maxHeartbeats 1600000
variable {K : Type} [Field K] (s : K →+* ℂ) {Y : SchFT K[X]} {W : SchFT K}
    (a : forget Y ⟶ W) [IsOpenImmersion a.hom] {U : Set ℂ} (ne : 1 ∉ U)
    {w : ℂ} (hw : w ∈ U)
omit [IsOpenImmersion a.hom] in
theorem image_tick :
    range (inc (place hw (clock s a))) = tick s a ⁻¹' {(⟨w,hw⟩ : U)} := by
  ext x
  constructor
  · rintro ⟨v,rfl⟩
    exact Subtype.ext v.property
  · intro (h : tick s a x = ⟨w,hw⟩)
    exact ⟨⟨x.val,congrArg Subtype.val h⟩,rfl⟩

include ne
theorem full [IsProper Y.π] [AnalyticMoves] (cv : Convex ℝ U)
    (good : ∀ z ∈ U, ∀ y : Y.X.pt ℂ, Y.π.pt y = point s z → Y.π.SmoothAt y.support)
    (j : ℤ) : Function.Bijective (pullH ℚ (inc (place hw (clock s a))) j) :=
  cap cv (clock_square s a ne) Y.π.isProperMap_pt
    (fun x => (good _ x.property _ (ticking s a ne x)).canMove)
    (.inclusion (place hw (clock s a))) (image_tick s a hw) j

theorem edge {V : SchFT K[X]} (f : Y ⟶ V) [IsClosedImmersion f.hom] [IsProper V.π]
    (E : Set (W.pt (Sp.pt s))) (D : Set (V.X.pt ℂ)) (cv : Convex ℝ U)
    (closed : IsClosed D) (lift : D ⊆ range f.hom.pt)
    (cut : ∀ x : clock s a ⁻¹' U, x.val ∈ E ↔ f.hom.pt (back s a ne x).val ∈ D)
    (good : ∀ z ∈ U, ∀ y : V.X.pt ℂ, V.π.pt y = point s z → CanMove V.π.pt D y)
    (j : ℤ) : Function.Bijective (pullH ℚ (rim E (place hw (clock s a))) j) := by
  let R := (clock s a ⁻¹' U) ∩ E
  let k : R → clock s a ⁻¹' U := Set.inclusion inter_subset_left
  let p : R → U := tick s a ∘ k
  let i : R → V.X.pt ℂ := fun x => f.hom.pt (back s a ne (k x)).val
  have sq := clock_square s a ne
  have comm (x : R) : V.π.pt (i x) = point s (p x).val := by
    change V.π.pt (f.hom.pt _) = _
    rw [← pt_comp,f.over]
    exact sq.comm (k x)
  have emb : IsEmbedding (fun x : R => (i x,p x)) :=
    (f.hom.isEmbedding_pt.prodMap IsEmbedding.id).comp (sq.isEmbedding.comp (.inclusion inter_subset_left))
  refine cap_closed (i := i) (p := p) (q := V.π.pt) (t := fun z : U => point s z.val)
    (w := ⟨w,hw⟩) cv comm emb (fun x => (cut (k x)).mp x.property.2)
    ?_ V.π.isProperMap_pt ((cont_point s).comp continuous_subtype_val) closed
    (fun x => good _ (p x).property _ (comm x)) (.inclusion (inter_subset_inter (place hw (clock s a)) (subset_refl E))) ?_ j
  · intro y hy b eq
    obtain ⟨v,rfl⟩ := lift hy
    rw [← pt_comp,f.over] at eq
    obtain ⟨x,hx,ex⟩ := sq.lift v b eq
    have h : x.val ∈ E := (cut x).mpr (by rw [hx]; exact hy)
    refine ⟨⟨x.val,x.property,h⟩,?_,ex⟩
    exact congrArg f.hom.pt hx
  · ext x
    constructor
    · rintro ⟨v,rfl⟩
      exact Subtype.ext v.property.1
    · intro (h : p x = ⟨w,hw⟩)
      exact ⟨⟨x.val,congrArg Subtype.val h,x.property.2⟩,rfl⟩

#print axioms full
#print axioms edge
end AbsoluteHodge.Bridge.Affine.Pencil.Kernel
