module
public import Bridge.Points
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.QP.Pt
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.AnalyticPt
public import OAI.NumberTheory.Transcendence.Lefschetz.An

/-! Forget smooth quasi-projectivity and compare the two complex point functors.
The inverse is continuous on affine charts, without a properness hypothesis. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge
open AlgebraicGeometry CategoryTheory Filter Topology
open OAI.NumberTheory.BirchSwinnertonDyer.BSD
open Common Plate
open scoped Common.Analytic

variable {R A B : Type} [CommRing R] [CommRing A] [CommRing B]
  {X Y : QP R}

def asSFT (X : QP R) : SchFT R where
  X := X.space.scheme.left
  π := X.space.scheme.hom
  sft := {}

/-- Projection to the underlying scheme morphism. -/
def asSFTMap (u : X ⟶ Y) : asSFT X ⟶ asSFT Y :=
  ⟨u.hom.scheme.left, Over.w u.hom.scheme⟩

def qpToSFT (R : Type) [CommRing R] : QP R ⥤ SchFT R where
  obj := asSFT
  map := asSFTMap
  map_id X := SFT.Hom.ext (congrArg (fun a => a.left) (Sch.scheme_id X.space))
  map_comp u v := SFT.Hom.ext (congrArg (fun a => a.left) (Sch.scheme_comp u.hom v.hom))

def asSFTPt (X : QP R) (f : R →+* A) :
    X.space.pt f ≃ (asSFT X).pt (Sp.pt f) :=
  (X.space.model.equiv f).trans (asSchPt (asSFT X) f)

theorem asSFTPt_probe (X : QP R) (f : R →+* A) (x : X.space.pt f) :
    (asSFTPt X f x).val.hom = X.space.probe x := rfl

theorem asSFTPt_map (X : QP R) (f : R →+* A) (g : R →+* B)
    (i : A →+* B) (h : i.comp f = g) (x : X.space.pt f) :
    (asSFTPt X g (X.space.map i h x)).val = (asSFTPt X f x).val.map i :=
  Scheme.pt.ext (Sch.probe_map i h x)

theorem asSFTPt_natural (u : X ⟶ Y) (f : R →+* A) (x : X.space.pt f) :
    asSFTPt Y f (u.hom.app f x) = (asSFTMap u).pt (asSFTPt X f x) :=
  Subtype.ext (Scheme.pt.ext (Sch.probe_app u.hom x))

variable (X) (σ : R →+* ℂ)

theorem continuous_asSFTPt : Continuous (asSFTPt X σ) := by
  apply (Sch.continuous_iff_plotEval _).mpr
  intro Z _ x
  have hc : Continuous (fun z : Z => Sp.pt (ContinuousMap.evalAlgHom ℂ ℂ z).toRingHom) :=
    Sp.continuous_pt_iff.mpr fun a => a.continuous
  apply Continuous.subtype_mk
  apply ((X.space.probe x).continuous_pt.comp hc).congr
  intro z
  exact (asSFTPt_map X _ σ (ContinuousMap.evalAlgHom ℂ ℂ z).toRingHom rfl x).symm

theorem asSFTPt_symm_support (y : (asSFT X).pt (Sp.pt σ)) :
    X.space.support ((asSFTPt X σ).symm y) = y.val.support := by
  exact congrArg (fun z => z.val.support) ((asSFTPt X σ).apply_symm_apply y)

theorem continuous_asSFTPt_symm : Continuous (asSFTPt X σ).symm := by
  apply continuous_iff_continuousAt.mpr
  intro y
  obtain ⟨c,hc⟩ := X.space.exists_affChart_contains ((asSFTPt X σ).symm y)
  apply (c.continuousAt_iff hc).mpr
  have hU : ∀ᶠ z in 𝓝 y, c.contains ((asSFTPt X σ).symm z) := by
    simp only [c.contains_iff, asSFTPt_symm_support] at hc ⊢
    exact (Scheme.pt.continuous_support.comp continuous_subtype_val).continuousAt.eventually
      (c.opens.isOpen.eventually_mem hc)
  refine ⟨hU, fun s => ?_⟩
  obtain ⟨v,hv⟩ := Sch.exists_eventually_lift
    (hU.mono fun t ht => (c.contains_iff_range _).mp ht)
  have hp : ContinuousAt (fun z => Sp.pt (v z).val) y := by
    apply (X.space.probe c.pt).isOpenEmbedding_pt.isEmbedding.continuousAt_iff.mpr
    have hy : ContinuousAt (fun z : (asSFT X).pt (Sp.pt σ) => z.val) y :=
      continuous_subtype_val.continuousAt
    apply hy.congr
    filter_upwards [hv] with t ht
    have he := (asSFTPt_map X c.a σ (v t).val (v t).property c.pt).symm
    change _ = (asSFTPt X σ (c.hom.app σ (v t))).val at he
    rw [ht, Equiv.apply_symm_apply] at he
    exact he.symm
  apply ((Sp.continuous_toRingHom_apply c.S s).continuousAt.comp hp).congr
  filter_upwards [hv] with t ht
  rw [← ht, c.coord_app, Function.comp_apply, Sp.toRingHom_pt]

def asSFTHomeo : X.pt σ ≃ₜ (asSFT X).pt (Sp.pt σ) where
  toEquiv := asSFTPt X σ
  continuous_toFun := continuous_asSFTPt X σ
  continuous_invFun := continuous_asSFTPt_symm X σ

variable {X}

theorem asSFTHomeo_natural (u : X ⟶ Y) (x : X.pt σ) :
    asSFTHomeo Y σ (u.pt σ x) = (asSFTMap u).pt (asSFTHomeo X σ x) :=
  asSFTPt_natural u σ x

def asSFTPtIso : QP.ptFunctor σ ≅ qpToSFT R ⋙ SFT.anFunctor (Sp.pt σ) :=
  NatIso.ofComponents (fun Z => TopCat.isoOfHomeo (asSFTHomeo Z σ))
    (fun u => TopCat.ext (asSFTHomeo_natural σ u))

instance qpToSFT_faithful : (qpToSFT R).Faithful where
  map_injective {U V} u v h := by
    apply QP.hom_ext
    apply (Sch.toOver R).map_injective
    ext1
    exact congrArg SFT.Hom.hom h

instance qpToSFT_full : (qpToSFT R).Full where
  map_surjective {U V} u := by
    let v : U.space.scheme ⟶ V.space.scheme := Over.homMk u.hom u.over
    refine ⟨⟨(Sch.toOver R).preimage v⟩, SFT.Hom.ext ?_⟩
    exact congrArg (fun a => a.left) ((Sch.toOver R).map_preimage v)

theorem asSFTPtIso_apply (X : QP R) (x : X.pt σ) :
    (asSFTPtIso σ).hom.app X x = asSFTHomeo X σ x := rfl

section Recover
variable (U : SchFT R) (hs : Smooth U.π) (hp : IsProjective U.π)

/-- The scheme recovered from the projective object is the original one. -/
def asSFTRecover : asSFT (asQP U hs hp) ≅ U :=
  SFT.isoMk ((Over.forget _).mapIso (asSchIso U)) (asSchIso_over U)

theorem asSFTRecover_pt (f : R →+* A) (x : (asSch U).pt f) :
    (asSFTRecover U hs hp).hom.pt (asSFTPt (asQP U hs hp) f x) = asSchPt U f x :=
  Subtype.ext (Scheme.pt.ext (congrArg (fun a => a.left)
    (Sch.compareModel_app (asSch U).model (originalModel U) f x)))

theorem asSFTRecover_homeo (x : (asQP U hs hp).pt σ) :
    (asSFTRecover U hs hp).hom.pt (asSFTHomeo (asQP U hs hp) σ x) =
      asQPHomeo U hs hp σ x :=
  asSFTRecover_pt U hs hp σ x

end Recover
end AbsoluteHodge.Bridge
