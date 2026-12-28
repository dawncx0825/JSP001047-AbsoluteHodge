module
public import Bridge.OrbitRealCross

/-! Specialization to a smooth auxiliary member. It need not belong
to the selected principal open of good parameters. -/
@[expose] public noncomputable section
set_option maxHeartbeats 850000
namespace AbsoluteHodge.Bridge.Disk.Ambient
open AlgebraicGeometry CategoryTheory SFT Set Topology
open OAI.NumberTheory.Transcendence Betti MumfordTate.M WeakLefschetz

variable {F : Farm} {G : TameFamily F} {I : F.X.X.IdealSheafData}
    (f : C((F.X.closedSub I).pt ratCx,G.total))
    (eq : (G.p.an ratCx).comp f = (F.X.closedImm I).an ratCx)

include eq in
theorem cuts_open :
    let i := inc F
    let j := F.A.closedImm (I.comap i.hom)
    ∃ w : C((F.A.closedSub (I.comap i.hom)).pt ratCx,G.part F.U), IsEmbedding w ∧
      range w = G.locIn F.U ⁻¹' range f ∧ (G.locOut F.U).comp w = j.an ratCx := by
  let i := inc F
  let v := i.closedSub _ I le_rfl
  let j := F.A.closedImm (I.comap i.hom)
  have sq : (G.p.an ratCx).comp (f.comp (v.an ratCx)) =
      (i.an ratCx).comp (j.an ratCx) := by
    rw [← ContinuousMap.comp_assoc,eq]
    exact an_comm ratCx (i.closedSub_imm _ I le_rfl)
  obtain ⟨w,hw,hw'⟩ := lift G _ _ sq
  refine ⟨w, IsEmbedding.of_comp w.continuous (G.locOut F.U).continuous ?_, ?_,hw'⟩
  · change IsEmbedding ((G.locOut F.U).comp w)
    rw [hw']
    exact j.isEmbedding_an _
  have sq' := i.isPullback_closedSub I
  have : IsOpenImmersion v.hom := MorphismProperty.of_isPullback sq'.flip
    (inferInstanceAs (IsOpenImmersion i.hom))
  ext x
  constructor
  · rintro ⟨y,rfl⟩
    exact ⟨v.an ratCx y, (DFunLike.congr_fun hw y).symm⟩
  rintro ⟨y,hy⟩
  have mem : y ∈ range (v.an ratCx) := by
    rw [SFT.Hom.range_an,mem_anSet]
    change y.val.support ∈ range (i.closedSub _ I le_rfl).hom
    rw [range_cart_sq sq',show i = F.X.openImm F.U from rfl,openImm_hom,Scheme.Opens.range_ι]
    have e := DFunLike.congr_fun eq y
    have he : (G.p.an ratCx) (G.locIn F.U x) = (F.X.closedImm I).an ratCx y :=
      (congrArg (G.p.an ratCx) hy.symm).trans e
    change ((F.X.closedImm I).an ratCx y).val.support ∈ F.U
    rw [← he]
    exact (G.mem_locus _ _).mp (mem_range_self x)
  obtain ⟨z,rfl⟩ := mem
  exact ⟨z,(G.embedding_locIn F.U).injective ((DFunLike.congr_fun hw z).trans hy)⟩

include eq in
theorem cuts_injective (a : G.P) (fiber : range f = G.f ⁻¹' {a})
    (zero : ZeroAt ratCx ℚ F.r F.A (I.comap (inc F).hom)) :
    Function.Injective (pullH ℚ f F.r) := by
  obtain ⟨w,hw,hr,hj⟩ := cuts_open f eq
  let j := F.A.closedImm (I.comap (inc F).hom)
  have bij := relPullH_bijective ℚ w (j.an ratCx) (G.locOut F.U) (.id _) hj
    (G.locOut_bijective ℚ le_rfl) (by simp [Function.bijective_id]) F.r
  have : Subsingleton (relCohom ℚ (j.an ratCx) F.r) := zero
  have : Subsingleton (relCohom ℚ w F.r) := bij.surjective.subsingleton
  have : Subsingleton (subH ℚ (G.locIn F.U ⁻¹' range f) F.r) :=
    (subEquiv ℚ w _ hw hr _).injective.subsingleton
  have spec := G.support_specialize a
  rw [← fiber] at spec
  have br := Support.bijective_of_range ℚ (G.locus F.U) (G.locIn F.U)
    (mapsTo_preimage _ (range f)) (G.embedding_locIn F.U).isEmbedding rfl rfl
    (Support.flip ℚ spec F.r)
  have hs : Subsingleton (subH ℚ (range f) F.r) := br.injective.subsingleton
  have hf : IsEmbedding f := IsEmbedding.of_comp f.continuous (G.p.an ratCx).continuous
    (by change IsEmbedding ((G.p.an ratCx).comp f); rw [eq];exact (F.X.closedImm I).isEmbedding_an _)
  have ht := (subEquiv ℚ f _ hf rfl F.r).surjective.subsingleton
  rw [injective_iff_map_eq_zero]
  intro x hx
  obtain ⟨y,rfl⟩ := (exact_πH_pullH ℚ _ F.r x).mp hx
  rw [ht.elim y 0,map_zero]

end AbsoluteHodge.Bridge.Disk.Ambient
