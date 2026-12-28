module
public import Bridge.CurveInvariantCover
public import Bridge.CurveInvariantScheme
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GeomConn.GeomConn
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Order

/-! Coordinates on the marked orbit cover. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge
open AlgebraicGeometry CategoryTheory
open OAI.NumberTheory.BirchSwinnertonDyer
open BSD Common Plate
open scoped Common.Analytic

variable {k K : Type} [Field k] [Field K] {R : Type} [CommRing R] {a : k →+* R}

theorem affine_cover_coordinates {Y : Sch k} {u : Y ⟶ Sch.spec a} (hu : u.IsEtCover) :
    ∃ (S : Type) (_ : CommRing S) (b : R →+* S)
      (e : Sch.spec (b.comp a) ≅ Y), b.IsEtCover ∧ e.hom ≫ u = Sch.specMap b rfl := by
  have : IsAffine (Sch.spec a).scheme.left := Sch.Aff.scheme _
  have := hu.finite
  have : Y.Aff := ⟨isAffine_of_isAffineHom u.scheme.left⟩
  let e := (Sch.affIso Y).symm
  let c := algebraMap k Y.Func
  let x := (e.hom ≫ u).app c (Sch.specId c)
  have he : e.hom ≫ u = Sch.specMap x.1 x.2 := (Sch.ofPt_specId _).symm
  have hb := (Sch.isEtCover_specMap x.1 x.2).mp
    (he ▸ (Sch.NatHom.IsEtCover.of_isIso e.hom).comp hu)
  have aux (d : k →+* Y.Func) (hd : x.1.comp a = d) (g : Sch.spec d ≅ Y)
      (hg : g.hom ≫ u = Sch.specMap x.1 hd) :
      ∃ f : Sch.spec (x.1.comp a) ≅ Y, f.hom ≫ u = Sch.specMap x.1 rfl := by
    subst d
    exact ⟨g,hg⟩
  obtain ⟨f,hf⟩ := aux c x.2 e he
  exact ⟨Y.Func,_,x.1,f,hb,hf⟩

theorem affine_curve_of_cover [IsAlgClosed k] {X Y : Sch k} [X.IsAffineCurve]
    {u : Y ⟶ X} (hu : u.IsEtCover) (σ : k →+* ℂ) [ConnectedSpace (Y.pt σ)] :
    Y.IsAffineCurve := by
  have := hu.finite
  have := hu.etale
  refine ⟨by rw [← Over.w u.scheme]; infer_instance, Sch.smooth_dim_etale u,?_⟩
  have : LocallyOfFiniteType Y.scheme.hom := by rw [← Over.w u.scheme]; infer_instance
  have d : Dense (Set.range (Y.support (f := σ))) := by
    apply (Sch.dense_support (X := Y)).mono
    rintro _ ⟨z,rfl⟩
    exact ⟨Y.map σ rfl z,Y.support_map σ rfl z⟩
  have : PreconnectedSpace Y.scheme.left :=
    preconnectedSpace_iff_univ.mpr
      (d.closure_eq ▸ (isPreconnected_range (Y.continuous_support σ)).closure)
  obtain ⟨y⟩ := (inferInstance : Nonempty (Y.pt σ))
  obtain ⟨x,_⟩ := Y.component_contains_point σ y
  exact GeomConn.of_section _ (Y.probe x) ((Y.probe_over x).trans spMap_id)

theorem spec_orbit_cover [IsAlgClosed k] [IsAlgClosed K]
    [(Sch.spec a).IsAffineCurve] (r : k →+* K) (t : K →+* ℂ)
    [OpenLC ((Sch.spec a).pt (t.comp r))]
    {F : (Sch.spec a).pt (t.comp r) → Type} (T : PathSys F)
    (j : (Sch.spec a).pt r) (v : F ((Sch.spec a).map t rfl j))
    (h : (Set.range fun p : PathQ ((Sch.spec a).map t rfl j)
      ((Sch.spec a).map t rfl j) => T.along p v).Finite) :
    ∃ (S : Type) (_ : CommRing S) (b : R →+* S), b.IsEtCover ∧ (Sch.spec (b.comp a)).IsAffineCurve ∧
      ∃ (z : (Sch.spec (b.comp a)).pt r), (Sch.specMap b rfl).app r z = j ∧
      ∃ w : ∀ x, F ((Sch.specMap b rfl).app (t.comp r) x),
        (T.comap ((Sch.specMap b rfl).continuous_app (t.comp r))).Flat w ∧
        HEq (w ((Sch.spec (b.comp a)).map t rfl z)) v := by
  obtain ⟨Y,u,hu,hc,y,hy,w,hw,he⟩ := orbit_cover (Sch.spec a) (t.comp r) T _ v h
  obtain ⟨z,hz,hz'⟩ := etale_point_lift hu r t j y hy
  subst y
  obtain ⟨S,i,b,e,hb,he'⟩ := affine_cover_coordinates hu
  let z' := e.inv.app r z
  have hz' : e.hom.app r z' = z := congr($(e.inv_hom_id).app r z)
  have : ConnectedSpace ((Sch.spec (b.comp a)).pt (t.comp r)) :=
    (Sch.isoPtHomeo e (t.comp r)).connectedSpace_iff.mpr hc
  have hc' := affine_curve_of_cover ((Sch.isEtCover_specMap b (f := a) rfl).mpr hb) (t.comp r)
  refine ⟨S,i,b,hb,hc',z',?_,?_⟩
  · rw [← he', Sch.comp_app, hz', hz]
  · rw [← he']
    refine ⟨fun x => w (e.hom.app _ x),?_,?_⟩
    · rw [PathSys.comap_comp T (u.continuous_app _) (e.hom.continuous_app _)]
      exact hw.comap _
    · have aux (x y : Y.pt (t.comp r)) (hxy : x = y) : HEq (w x) (w y) := by subst x; rfl
      exact (aux _ _ ((e.hom.naturality t rfl z').trans (congrArg (Y.map t rfl) hz'))).trans he

end AbsoluteHodge.Bridge
