module
public import Bridge.OrbitRealSegre
public import OAI.NumberTheory.Transcendence.Geo.Point.ProdProperty
public import OAI.NumberTheory.Transcendence.Deep.ProjectiveLine.GmAn
public import OAI.NumberTheory.Transcendence.Geo.Betti.Turn
import Mathlib.AlgebraicGeometry.PullbackCarrier

/-! The open on the compactification is the required product,
scheme-theoretically. -/
@[expose] public noncomputable section
set_option maxHeartbeats 450000
namespace AbsoluteHodge.Bridge.Disk.Layers
open AlgebraicGeometry CategoryTheory Limits Set ProjectiveLine SFT
open OAI.NumberTheory.Transcendence MumfordTate.M

abbrev extendX (X : SchFT ℚ) : SchFT ℚ where
  X := ProjectiveLine X.X
  π := π X.X ≫ X.π
  sft := by
    have : IsSFT (π X.X) := inferInstanceAs (IsSFT (PSpace.rel (Fin 2) X.X).π)
    infer_instance

variable (X : SchFT ℚ)

def cylinder : (X.prod (Gm ℚ)).X ⟶ ProjectiveLine X.X :=
  (isPullback_map X.π).lift ((snd _ _).hom ≫ Gm.j ℚ) (fst _ _).hom
    (by rw [Category.assoc,Gm.j_π,(prod_pb X (Gm ℚ)).w])

@[reassoc (attr := simp)] lemma cylinder_π :
    cylinder X ≫ π X.X = (fst X (Gm ℚ)).hom :=
  (isPullback_map X.π).lift_snd ..

lemma cylinder_pb :
    IsPullback (cylinder X) (snd X (Gm ℚ)).hom (ProjectiveLine.map X.π) (Gm.j ℚ) := by
  refine IsPullback.of_right ?_ ((isPullback_map X.π).lift_fst ..) (isPullback_map X.π).flip
  rw [cylinder_π,Gm.j_π]
  exact prod_pb X (Gm ℚ)

instance open_cylinder : IsOpenImmersion (cylinder X) :=
  MorphismProperty.of_isPullback (cylinder_pb X).flip inferInstance

lemma open_of_pull {A B C T : Scheme.{0}} {a : A ⟶ B} {b : A ⟶ C}
    {f : B ⟶ T} {g : C ⟶ T} [IsOpenImmersion a] [IsOpenImmersion g]
    (h : IsPullback a b f g) : a.opensRange = f ⁻¹ᵁ g.opensRange := by
  apply TopologicalSpace.Opens.ext
  change range a = f ⁻¹' range g
  rw [← Scheme.Pullback.range_fst, ← h.isoPullback_inv_fst]
  exact (h.isoPullback.inv.surjective.range_comp a).symm

lemma cylinder_range :
    (cylinder X).opensRange = chart X.X 0 ⊓ chart X.X 1 := by
  rw [open_of_pull (cylinder_pb X),Gm.opensRange_j,Scheme.Hom.preimage_inf,
    map_preimage_chart,map_preimage_chart]

variable (V : X.X.Opens)

instance open_map {S : Scheme.{0}} (V : S.Opens) :
    IsOpenImmersion (ProjectiveLine.map V.ι) :=
  MorphismProperty.of_isPullback (isPullback_map V.ι).flip inferInstance

def enter : ((X.openSub V).prod (Gm ℚ)).X ⟶ ProjectiveLine X.X :=
  cylinder (X.openSub V) ≫ ProjectiveLine.map V.ι

instance open_enter : IsOpenImmersion (enter X V) := by
  unfold enter
  infer_instance

lemma enter_range : (enter X V).opensRange = extendOpen V := by
  unfold enter
  rw [Scheme.Hom.opensRange_comp,cylinder_range]
  have eq : chart (X.openSub V).X 0 ⊓ chart (X.openSub V).X 1 =
      ProjectiveLine.map V.ι ⁻¹ᵁ (chart X.X 0 ⊓ chart X.X 1) := by
    rw [Scheme.Hom.preimage_inf,map_preimage_chart,map_preimage_chart]
  rw [eq,Scheme.Hom.image_preimage_eq_opensRange_inf,open_of_pull (isPullback_map V.ι),
    Scheme.Opens.opensRange_ι,extendOpen,inf_assoc]

lemma enter_eq :
    range (extendOpen V).ι = range (enter X V) :=
  (Scheme.Opens.range_ι _).trans (congrArg (fun U : (ProjectiveLine X.X).Opens =>
    (U : Set (ProjectiveLine X.X))) (enter_range X V).symm)

def extensionIso :
    (extendX X).openSub (extendOpen V) ≅ (X.openSub V).prod (Gm ℚ) :=
  isoMk (IsOpenImmersion.isoOfRangeEq (extendOpen V).ι (enter X V) (enter_eq X V))
    (Subsingleton.elim ..)

@[reassoc] lemma extensionIso_fac :
    (extensionIso X V).hom.hom ≫ enter X V = (extendOpen V).ι :=
  IsOpenImmersion.isoOfRangeEq_hom_fac (extendOpen V).ι (enter X V) (enter_eq X V)

end AbsoluteHodge.Bridge.Disk.Layers
