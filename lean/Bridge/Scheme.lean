module
public import OAI.NumberTheory.Transcendence.Geo.Point.SFT
public import OAI.NumberTheory.Transcendence.Geo.Smooth.Basic
public import OAI.NumberTheory.Transcendence.Geo.Proj.Chart
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.GeometryQP

@[expose] public section
noncomputable section
namespace AbsoluteHodge.Bridge
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common
open OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate

variable {R A B ι : Type} [CommRing R] [CommRing A] [CommRing B]

namespace Atlas

/-- The product with absolute projective space represents relative points. -/
def relative (R ι : Type) [CommRing R] : Over (Sp R) :=
  Over.mk (prod.fst : Sp R ⨯ PSpace ι ⟶ Sp R)

def standardModel (R ι : Type) [CommRing R] :
    SchemeModel (fun {A} _ (_ : R →+* A) => Sp A ⟶ PSpace ι)
      (fun u _ x => spMap u ≫ x) where
  obj := relative R ι
  equiv a :=
    { toFun := fun x => Over.homMk (prod.lift (spMap a) x) (prod.lift_fst _ _)
      invFun := fun x => x.left ≫ prod.snd
      left_inv := fun _ => prod.lift_snd _ _
      right_inv := fun x => by
        ext1
        apply prod.hom_ext
        · exact (prod.lift_fst ..).trans (Over.w x).symm
        · exact prod.lift_snd .. }
  naturality u h x := by
    ext1
    change prod.lift _ _ = spMap u ≫ prod.lift _ _
    apply prod.hom_ext
    · rw [prod.lift_fst, Category.assoc, prod.lift_fst, ← spMap_comp, h]
    · rw [prod.lift_snd, Category.assoc, prod.lift_snd]

@[instance_reducible]
def standard (R ι : Type) [CommRing R] : Sch R where
  pt {A} _ _ := Sp A ⟶ PSpace ι
  map u _ x := spMap u ≫ x
  representable := ⟨standardModel R ι⟩

def patch (R : Type) [CommRing R] (i : ι) : (standard R ι).OpenSub where
  contains := fun {_} _ {_} x => ⊤ ≤ x ⁻¹ᵁ PSpace.chart i
  definesOpen := by
    apply Sch.DefinesOpen.of_affine
    intro A _ a x
    refine ⟨x ⁻¹ᵁ PSpace.chart i, ?_⟩
    intro B _ u
    constructor
    · rintro h _ ⟨z,rfl⟩
      exact h (show z ∈ (⊤ : (Sp B).Opens) from trivial)
    · intro h z _
      exact h ⟨z,rfl⟩

theorem patch_cover (R ι : Type) [CommRing R] :
    Sch.IsCover (fun i : ι => (patch R i).ι) := by
  apply Sch.IsCover.of_field (fun _ => inferInstance)
  intro K _ a y
  let z : Sp K := Classical.ofNonempty
  obtain ⟨i, hi⟩ := PSpace.exists_mem_chart ((show Sp K ⟶ PSpace ι from y) z)
  refine ⟨i, ((patch R i).range_ι_app y).mpr ?_⟩
  intro t _
  rw [Subsingleton.elim t z]
  exact hi

variable {i j : ι} {f : Sp A ⟶ PSpace ι}

/-- Normalized coordinate in the affine probe ring. -/
def coord (h : ⊤ ≤ f ⁻¹ᵁ PSpace.chart i) (j : ι) : A :=
  (Scheme.ΓSpecIso (.of A)).hom (f.appLE _ _ h (PSpace.ratio i j))

theorem coord_self (h : ⊤ ≤ f ⁻¹ᵁ PSpace.chart i) : coord h i = 1 := by
  rw [coord, PSpace.ratio_self, map_one, map_one]

theorem coord_map (h : ⊤ ≤ f ⁻¹ᵁ PSpace.chart i) (u : A →+* B)
    (h' : ⊤ ≤ (spMap u ≫ f) ⁻¹ᵁ PSpace.chart i) (j : ι) :
    coord h' j = u (coord h j) := by
  unfold coord
  rw [← Scheme.Hom.appLE_appTop_apply (spMap u) f _ h]
  exact DFunLike.congr_fun (CommRingCat.hom_ext_iff.mp
    (Scheme.ΓSpecIso_naturality (CommRingCat.ofHom u))) _

theorem coord_mul (hi : ⊤ ≤ f ⁻¹ᵁ PSpace.chart i) (hj : ⊤ ≤ f ⁻¹ᵁ PSpace.chart j) (k : ι) :
    coord hi j * coord hj k = coord hi k := by
  unfold coord
  rw [← map_mul]
  congr 1
  apply (Sp A).germOs_ext
  intro x hx
  rw [map_mul]
  have eq (a b : ι) (ha : ⊤ ≤ f ⁻¹ᵁ PSpace.chart a) :
      (Sp A).germOs ⊤ x hx (f.appLE _ _ ha (PSpace.ratio a b)) =
      f.mapOs x ((PSpace ι).germOs _ _ (ha hx) (PSpace.ratio a b)) :=
    DFunLike.congr_fun (f.comp_germOs_appLE ha hx).symm _
  rw [eq, eq, eq, ← map_mul]
  exact congrArg (f.mapOs x) (PSpace.germ_ratio_mul i j k _ (hi hx) (hj hx))

theorem coord_unit (hi : ⊤ ≤ f ⁻¹ᵁ PSpace.chart i) (j : ι) :
    IsUnit (coord hi j) ↔ ⊤ ≤ f ⁻¹ᵁ PSpace.chart j := by
  constructor
  · intro hu x hx
    have hu' := hu.map (Scheme.ΓSpecIso (.of A)).inv.hom
    rw [coord, Iso.hom_inv_id_apply] at hu'
    have h := hu'.map ((Sp A).germOs ⊤ x hx)
    have e := DFunLike.congr_fun (f.comp_germOs_appLE hi hx).symm (PSpace.ratio i j)
    exact (PSpace.isUnit_germ_ratio i j (f x) (hi hx)).mp
      ((isUnit_map_iff (f.mapOs x) _).mp (e ▸ h))
  · intro hj
    exact IsUnit.of_mul_eq_one _ ((coord_mul hi hj i).trans (coord_self hi))

def normalized (hi : ⊤ ≤ f ⁻¹ᵁ PSpace.chart i) : PS.ChartPt i A :=
  PS.ChartPt.of (coord hi) (coord_self hi)

theorem norm_z (hi : ⊤ ≤ f ⁻¹ᵁ PSpace.chart i) (j : ι) :
    (normalized hi).z j = coord hi j := by rw [normalized, PS.ChartPt.z_of]

theorem norm_ext {g : Sp A ⟶ PSpace ι} (hf : ⊤ ≤ f ⁻¹ᵁ PSpace.chart i)
    (hg : ⊤ ≤ g ⁻¹ᵁ PSpace.chart i) (he : normalized hf = normalized hg) : f = g := by
  apply PSpace.hom_ext_chart i hf hg
  intro j _
  have h : coord hf j = coord hg j := by rw [← norm_z, ← norm_z hg, he]
  unfold coord at h
  simpa only [Iso.hom_inv_id_apply] using congrArg (Scheme.ΓSpecIso (.of A)).inv h

/-- The two sets of normalized coordinates give the same projective point
on each overlap. The cocycle identity works over arbitrary probe rings. -/
theorem norm_overlap (hi : ⊤ ≤ f ⁻¹ᵁ PSpace.chart i) (hj : ⊤ ≤ f ⁻¹ᵁ PSpace.chart j) :
    (normalized hi).val = (normalized hj).val := by
  have hu := (coord_unit hi j).mpr hj
  have inJ : (normalized hi).val.InChart j := by
    rw [(normalized hi).coords.inChart_iff, norm_z]
    exact hu
  let w : PS.ChartPt j A := ⟨(normalized hi).val, inJ⟩
  have he : w = normalized hj := by
    apply PS.ChartPt.ext
    intro k _
    apply hu.mul_left_cancel
    have h := (normalized hi).coords.cross w.coords j k
    rw [norm_z, norm_z, PS.ChartPt.z_self, mul_one] at h
    rw [h, norm_z, coord_mul]
  exact congrArg Subtype.val he

theorem norm_iff {g : Sp A ⟶ PSpace ι} (hi : ⊤ ≤ f ⁻¹ᵁ PSpace.chart i)
    (hj : ⊤ ≤ g ⁻¹ᵁ PSpace.chart j) :
    (normalized hi).val = (normalized hj).val ↔ f = g := by
  constructor
  · intro eq
    have hj' : ⊤ ≤ f ⁻¹ᵁ PSpace.chart j := by
      rw [← coord_unit hi, ← norm_z, ← (normalized hi).coords.inChart_iff, eq]
      exact (normalized hj).property
    exact norm_ext hj' hj (Subtype.ext ((norm_overlap hi hj').symm.trans eq))
  · rintro rfl
    exact norm_overlap hi hj

def patchMap (R : Type) [CommRing R] (i : ι) : (patch R i).obj ⟶ PS.chart R i where
  app _ x := normalized x.property
  naturality u h x := by
    apply PS.ChartPt.ext
    intro j _
    exact (norm_z _ _).trans ((coord_map x.property u _ j).trans
      ((congrArg u (norm_z x.property j)).symm.trans (PS.ChartPt.z_map _ u j).symm))

theorem patchMap_bijective (i : ι) (a : R →+* A) : Function.Bijective ((patchMap R i).app a) := by
  constructor
  · intro x y h
    exact Subtype.ext (norm_ext x.property y.property h)
  · intro x
    change PS.ChartPt i A at x
    obtain ⟨g,hg,he⟩ := PSpace.exists_hom_chart (T := Sp A) i
      (fun j => (Scheme.ΓSpecIso (.of A)).inv (x.z j.val))
    refine ⟨⟨g, hg⟩, ?_⟩
    change normalized hg = x
    apply PS.ChartPt.ext
    intro j hj
    rw [norm_z, coord, he ⟨j,hj⟩, Iso.inv_hom_id_apply]

def patchIso (R : Type) [CommRing R] (i : ι) : (patch R i).obj ≅ PS.chart R i :=
  Sch.isoOfBijective (patchMap R i) (patchMap_bijective i)

theorem patch_iff {a : R →+* A} (x : (patch R i).obj.pt a) (y : (patch R j).obj.pt a) :
    ((patchIso R i).hom ≫ PS.incl R i).app a x =
    ((patchIso R j).hom ≫ PS.incl R j).app a y ↔
    (patch R i).ι.app a x = (patch R j).ι.app a y :=
  norm_iff x.property y.property

theorem exists_iso (R ι : Type) [CommRing R] : Nonempty (standard R ι ≅ PS R ι) := by
  obtain ⟨u,hu⟩ := (patch_cover R ι).exists_glue (fun i => (patchIso R i).hom ≫ PS.incl R i)
    (fun _ _ _ _ _ x y => (patch_iff x y).mpr)
  obtain ⟨v,hv⟩ := (PS.cover R ι).exists_glue (fun i => (patchIso R i).inv ≫ (patch R i).ι)
    (by
      intro i j A _ a x y h
      apply (patch_iff ((patchIso R i).inv.app a x) ((patchIso R j).inv.app a y)).mp
      rw [← Sch.comp_app, ← Sch.comp_app, Iso.inv_hom_id_assoc, Iso.inv_hom_id_assoc]
      exact h)
  refine ⟨⟨u,v,?_,?_⟩⟩
  · apply (patch_cover R ι).hom_ext
    intro i
    rw [← Category.assoc, hu, Category.assoc, hv, Iso.hom_inv_id_assoc, Category.comp_id]
  · apply (PS.cover R ι).hom_ext
    intro i
    rw [← Category.assoc, hv, Category.assoc, hu, Iso.inv_hom_id_assoc, Category.comp_id]

/-- Projective spaces in the two libraries agree over the given affine base. -/
def projectiveIso (R ι : Type) [CommRing R] : relative R ι ≅ (PS R ι).scheme :=
  Sch.modelMapIso (X := standard R ι) (Y := PS R ι)
    (standardModel R ι) (PS R ι).model (exists_iso R ι).some

end Atlas

variable (X : SchFT R)

/-- Use the original structure map over the same affine base. -/
@[instance_reducible]
def asSch : Sch R := Sch.ofOver (Over.mk X.π)

/-- The original model of the functor represented by the given scheme. -/
def originalModel : (asSch X).Model where
  obj := Over.mk X.π
  equiv _ := Equiv.refl _
  naturality _ _ _ := rfl

/-- The chosen model in the functor-of-points library is canonically
isomorphic over the base to the original finite-type scheme. -/
def asSchIso : (asSch X).scheme ≅ Over.mk X.π :=
  Sch.compareModel (X := asSch X) (asSch X).model (originalModel X)

theorem asSchIso_left : IsIso (asSchIso X).hom.left :=
  inferInstanceAs (IsIso ((Over.forget _).map (asSchIso X).hom))

theorem asSchIso_over : (asSchIso X).hom.left ≫ X.π = (asSch X).scheme.hom :=
  Over.w (asSchIso X).hom

theorem asSch_qproj (hp : IsProjective X.π) : QProj (asSch X) := by
  obtain ⟨I, hi, g, hg⟩ := hp.embedding
  let j : Over.mk X.π ⟶ Atlas.relative R I := Over.homMk (prod.lift X.π g) (prod.lift_fst ..)
  let i := (asSchIso X).hom ≫ j ≫ (Atlas.projectiveIso R I).hom
  let u : asSch X ⟶ PS R I := (Sch.toOver R).preimage i
  have hu : u.scheme = i := (Sch.toOver R).map_preimage i
  refine ⟨I,hi,u,?_⟩
  rw [hu]
  change IsImmersion ((asSchIso X).hom ≫ j ≫ (Atlas.projectiveIso R I).hom).left
  rw [Over.comp_left, Over.comp_left]
  have := asSchIso_left X
  have : IsIso (Atlas.projectiveIso R I).hom.left :=
    inferInstanceAs (IsIso ((Over.forget _).map (Atlas.projectiveIso R I).hom))
  have : IsClosedImmersion j.left := hg
  infer_instance

/-- Regard a smooth projective finite-type scheme as a Plate object. -/
def asQP (hs : Smooth X.π) (hp : IsProjective X.π) : QP R where
  space := asSch X
  smooth := by
    have := asSchIso_left X
    rw [← asSchIso_over X]
    infer_instance
  qc := by
    have := asSchIso_left X
    rw [← asSchIso_over X]
    infer_instance
  qp := asSch_qproj X hp

theorem asQP_proj (hs : Smooth X.π) (hp : IsProjective X.π) : (asQP X hs hp).Proj := by
  have := asSchIso_left X
  have := IsProjective.isProper X.π
  change IsProper (asSch X).scheme.hom
  rw [← asSchIso_over X]
  infer_instance

end AbsoluteHodge.Bridge
