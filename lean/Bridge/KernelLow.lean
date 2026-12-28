module
public import Bridge.KernelFiber
/-! Compact-support vanishing over one good parameter. The open
complement on that fiber is cut out by the same affine chart as on
the total space. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.Affine.Pencil.Kernel
open AlgebraicGeometry CategoryTheory Limits Set Topology Polynomial Scheme.Hom Scheme.pt
open OAI.NumberTheory.Transcendence Betti Betti.Support Disk.Nearby
set_option maxHeartbeats 1200000
variable {K : Type} [Field K] (s : K →+* ℂ) {Y : SchFT K[X]} {W : SchFT K}
    (a : forget Y ⟶ W) [IsOpenImmersion a.hom] (z : ℂ)

theorem low (wl : WeakLefschetz.Compact) [IsProper Y.π] (ne : z ≠ 1)
    (U : Y.X.Opens) (aff : IsAffineOpen U)
    {d : ℕ} {p : K[X]} (hp : p.eval₂ s z ≠ 0)
    (good : ∀ x, IsUnit (Sp.raw p (Y.π x)) → Y.π.SmoothAt x ∧ Y.π.rdim x = d) :
    Subsingleton (piece (a.an (Sp.pt s) '' {x | x.val.support ∈ U})ᶜ
      (Disk.Nearby.fiber (clock s a) z) ((d:ℤ)-1)) := by
  let r := eval₂RingHom s z
  let c := Y.cart (Sp.map r)
  let Z := Y.baseChange (Sp.map r)
  let V := c.hom ⁻¹ᵁ U
  let i := Z.openImm V
  have pr : IsProper Z.π := MorphismProperty.of_isPullback c.pb inferInstance
  have : IsAffineHom (Sp.map r) := isAffineHom_of_isAffine _
  have : IsAffineHom c.hom := MorphismProperty.of_isPullback c.pb.flip inferInstance
  have af : IsAffine (Z.openSub V).X := aff.preimage c.hom
  have h (x : Z.X) : Z.π.SmoothAt x ∧ Z.π.rdim x = d := by
    have e : IsUnit (Sp.raw p (Y.π (c.hom x))) := by
      rw [← comp_apply,c.pb.w,comp_apply,Sp.raw_unit_iff]
      intro m
      exact (Z.π x : PrimeSpectrum ℂ).isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _
        (show r p ∈ (Z.π x : PrimeSpectrum ℂ).asIdeal from m) hp.isUnit)
    have k := good _ e
    exact ⟨k.1.baseChange c.pb,(k.1.rdim_baseChange c.pb).trans k.2⟩
  have : Smooth Z.π := smooth_iff_forall_smoothAt.mpr fun x => (h x).1
  have sm : Smooth (Z.openSub V).π := by rw [← i.over];infer_instance
  have dm (x : (Z.openSub V).X) : (Z.openSub V).π.rdim x = d := by
    rw [← i.over,rdim_comp,rdim_of_etale,zero_add,(h _).2]
  have l := compact_low wl (RingHom.id ℂ) (Y := Z) V d pr sm af dm
    (show (d:ℤ)-1 < d by omega)
  have q : (Sp.map r).pt (Sp.pt (RingHom.id ℂ)) = point s z := by
    rw [Sp.map_pt,Sp.toRingHom_pt]
    rfl
  let f := c.pb.anHomeomorph q
  let g := a.an (Sp.pt s) ∘ insertAt s z ∘ f
  have sl : Disk.Nearby.Slice (Disk.Nearby.fiber (clock s a) z) id g := by
    have v := fiber_slice s a z ne
    refine ⟨v.emb,v.chart.comp f.isEmbedding,?_⟩
    change range ((a.an (Sp.pt s) ∘ insertAt s z) ∘ f) = _
    rw [Set.range_comp,f.surjective.range_eq,image_univ]
    exact v.image
  refine sl.low ?_ _ l
  intro x y e
  change x.val = a.an (Sp.pt s) (insertAt s z (f y)) at e
  rw [e,mem_compl_iff,(a.isOpenEmbedding_an _).injective.mem_set_image]
  change (c.hom.pt y.val).support ∉ U ↔ c.hom y.val.support ∉ U
  rw [support_pt]

#print axioms low
end AbsoluteHodge.Bridge.Affine.Pencil.Kernel
