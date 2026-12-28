module
public import Bridge.OrbitRealSlopeJet
import all OAI.NumberTheory.Transcendence.MumfordTate.M.FamArc

/-! Over one principal open meeting the origin, smoothness and
dimension follow from the actual pullback of the ordinary family
away from zero and the first-jet computation at zero. -/
@[expose] public noncomputable section
set_option maxHeartbeats 740000
namespace AbsoluteHodge.Bridge.Disk.Ambient.Centered
open AlgebraicGeometry CategoryTheory Limits Set Polynomial Scheme.Hom Scheme.pt IsLocalRing
open OAI.NumberTheory.Transcendence MumfordTate.M Cultivation Betti LineBundle
variable {F : Farm} {σ : Type} [Fintype σ] {A : Trial F σ}
    (D : Centered A) {c : Bubble σ} (j : Arc.BoundaryJet c)
    {Y : Scheme.{0}} {i : Y ⟶ Cusp.Space F.X}

theorem ordinary_stage (hi : i.IsHypersurface (naive A c))
    (o : 1 ∈ c.safe D.good) :
    ∃ d : ℚ[X], d.eval 0 ≠ 0 ∧ ∀ y : Y, IsUnit (param F X (i y)) →
      IsUnit (param F d (i y)) → (i ≫ stage F).SmoothAt y ∧ (i ≫ stage F).rdim y = F.r+1 := by
  let U := (Sp ℚ[X]).unitOpen (Sp.raw c.Q)
  have unit (z) : IsUnit (U.ι.spCoord c.Q z) :=
    (isUnit_rawMap U.ι _ z).mpr (Scheme.isUnit_of_mem_unitOpen z.property)
  obtain ⟨u,hu⟩ := Trial.exists_match unit
  let W := u ⁻¹ᵁ (P σ).unitOpen (Sp.raw D.q)
  let l := W.ι ≫ U.ι
  let g := W.ι ≫ u
  have safe (z) : IsUnit (Sp.raw D.q (g z)) := Scheme.isUnit_of_mem_unitOpen z.property
  obtain ⟨p,hp⟩ := exists_cut l.opensRange
  have ne : p ≠ 0 := by
    have mem : (evaluate 1).support ∈ U :=
      (Sp.regAt_raw ..).mem_unitOpen.mpr ((Trial.cx_unit ..).mpr o.1)
    obtain ⟨x,hx⟩ := (mem_range_pt_iff U.ι (evaluate 1)).mpr ⟨⟨_,mem⟩,rfl⟩
    have hw : x.support ∈ W := by
      apply (Sp.regAt_raw ..).mem_unitOpen.mpr
      rw [← support_pt,← D.mem_good,(hu.val _ _ hx).2]; exact o.2
    have h := (hp _).mp (show _ ∈ l.opensRange from ⟨⟨_,hw⟩,rfl⟩)
    intro e
    rw [e,map_zero,Pi.zero_apply] at h
    exact not_isUnit_zero h
  obtain ⟨d,eq,nd⟩ := p.exists_eq_pow_rootMultiplicity_mul_and_not_dvd ne 0
  rw [map_zero,sub_zero] at eq
  refine ⟨d,fun h => nd (dvd_iff_isRoot.mpr h),?_⟩
  have : IsSFT A.f := {}
  let Z : SFT W := ⟨_,pullback.snd A.f g⟩
  have sq : IsPullback (pullback.fst A.f g) Z.π A.f g := .of_hasPullback ..
  obtain ⟨k,hk⟩ := hi.exists_pullback (a := prod.map (𝟙 _) l) (A.arc_pull (hu.comp W.ι) sq)
  have pb : IsPullback k Z.π (i ≫ prod.snd) l := by
    simpa only [prod.lift_snd] using hk.paste_vert (Trial.square_prod_snd l F.X.X)
  have : IsOpenImmersion l := by unfold l;infer_instance
  have : IsOpenImmersion k := MorphismProperty.of_isPullback pb.flip inferInstance
  have r : range k = (i ≫ prod.snd) ⁻¹' range l := by
    simpa using Scheme.image_preimage_eq_of_isPullback pb.flip Set.univ
  have := (D.data (Y := Z) sq safe).1.smooth
  have : Smooth line := smooth_iff_forall_smoothAt.mpr fun z => (Sp.chart_polynomial z).smoothAt
  intro y hx hd
  have mem : y ∈ range k := by
    rw [r]
    apply (hp _).mpr
    apply (isUnit_rawMap prod.snd _ (i y)).mp
    change IsUnit (param F p (i y))
    rw [eq,map_mul,map_pow,Pi.mul_apply,Pi.pow_apply]; exact (hx.pow _).mul hd
  obtain ⟨z,rfl⟩ := mem
  have e : k ≫ i ≫ stage F = Z.π ≫ l ≫ line := by
    simpa only [stage,Category.assoc] using pb.w =≫ line
  have sm : (k ≫ i ≫ stage F).SmoothAt z := by rw [e]; exact smoothAt _ _
  refine ⟨sm.of_open,?_⟩
  have hr := ((k.smoothAt z).rdim_comp sm.of_open)
  rw [e,rdim_comp,rdim_comp,rdim_of_etale l,rdim_of_etale k,zero_add,zero_add,
    (D.data (Y := Z) sq safe).2] at hr
  rw [← hr]
  exact congrArg _ ((Sp.chart_polynomial _).rdim.trans (by simp))

theorem slope_stage [IsLocallyNoetherian (Cusp.Space F.X)]
    (hi : i.IsHypersurface (naive A c)) (o : 1 ∈ c.safe D.good) :
    ∃ d : ℚ[X], d.eval 0 ≠ 0 ∧ ∀ y : Y, i y ∈ openSlope A j d →
      (i ≫ stage F).SmoothAt y ∧ (i ≫ stage F).rdim y = F.r+1 := by
  obtain ⟨d,ne,h⟩ := D.ordinary_stage hi o
  refine ⟨d,ne,fun y hy => ?_⟩
  obtain ⟨a,b⟩ := (mem_slope A j d _).mp hy
  by_cases hz : IsUnit (param F X (i y))
  · exact h _ hz a
  · exact central_smooth j hi hz b

end AbsoluteHodge.Bridge.Disk.Ambient.Centered
