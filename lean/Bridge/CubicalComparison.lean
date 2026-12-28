module
public import Bridge.Cubical
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Sing.Basic

/-! The quasi-isomorphism zigzag from cubical cochains to Godement
cochains for the constant sheaf, and its effect on cohomology. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge
open OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate
open OAI.NumberTheory.Transcendence
open Filter Topology TopologicalSpace Opposite

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {M N : Type} [AddCommGroup M] [AddCommGroup N]

def degreeSingle (M : Type) [AddCommGroup M] :
    (Cx.single 0 M).Hom (degree (DG.single M)) where
  f i := {
    toFun v := (⟨Cx.single.val v, by
      by_cases hi : i = 0
      · subst i
        exact DG.single_deg _
      · rw [Cx.single.val_zero_of_ne v hi]
        exact (DG.single M).deg_zero _⟩ : (DG.single M).slice i)
    map_zero' := rfl
    map_add' _ _ := rfl }
  comm _ _ := rfl

theorem degreeSingle_qiso (M : Type) [AddCommGroup M] : (degreeSingle M).Qiso := by
  apply Cx.Hom.qiso_of_bijective
  intro i
  refine ⟨fun _ _ h => Cx.single.ext (congrArg (term _ i) h), ?_⟩
  intro v
  exact ⟨Cx.single.mk' (term (DG.single M) i v)
    (fun h => (DG.single_single M 0).vanishes h (term_deg v)), rfl⟩

def degreeArrow {A : Sheaf Y} {B : Sheaf X} {f : CMap X Y} (u : A.Map f B) :
    (degreeSheaf A).Arrow (degreeSheaf B) where
  base := TopSite.map f.toContinuousMap
  app x := degreeMap (u x)
  map _ := Sheets.map_pull_iff.mpr fun _ _ hs => degree_regAt.mpr (u.good (degree_regAt.mp hs))

def degreeHom {A B : Sheaf X} (u : A.Hom B) : (degreeSheaf A).Hom (degreeSheaf B) where
  app x := degreeMap (u x)
  map _ := Sheets.map_of_regAt fun _ _ hs => degree_regAt.mpr (u.good (degree_regAt.mp hs))

namespace Cubical
open Sing

variable (X M)
abbrev sheaf : CxSh (TopSite X) := degreeSheaf (CoSheaf X M)
abbrev constant : CxSh (TopSite X) := CxSh.const (TopSite X) (Cx.single 0 M)

def augmentation : (constant X M).Hom (sheaf X M) where
  app x := (degreeMap (CoSheaf.cnst X M x)).comp (degreeSingle M)
  map _ := Sheets.map_from_const fun a => Sheets.global_of_regAt fun _ =>
    degree_regAt.mpr ((CoSheaf.cnst X M).good
      (s := fun _ => Cx.single.val a) (.of_forall fun _ => rfl))

theorem augmentation_qiso [StronglyLocallyContractibleSpace X] :
    (augmentation X M).Qiso :=
  fun x => ((degree_qiso_iff _).mpr (CoSheaf.cnst_qi M x)).comp (degreeSingle_qiso M)

def toGlobal : (degree (Co X M)).Hom (sheaf X M).globalCx :=
  (degreeGlobal (CoSheaf X M)).comp (degreeMap (CoSheaf.toΓ X M))

theorem toGlobal_qiso [MetrizableSpace X] : (toGlobal X M).Qiso :=
  (Cx.Hom.qiso_of_bijective _ (degreeGlobal_bijective _)).comp
    ((degree_qiso_iff _).mpr (DG.Hom.qi_of_bijective _ (CoSheaf.toΓ_bijective X M)))

def toMiddle : (degree (Co X M)).Hom (sheaf X M).Rsections :=
  (sheaf X M).intoRsections.comp (toGlobal X M)

def fromConstant : (constant X M).Rsections.Hom (sheaf X M).Rsections :=
  (augmentation X M).rg

theorem toMiddle_qiso [MetrizableSpace X] : (toMiddle X M).Qiso :=
  ((degreeSheaf_flabby (CoSheaf X M) (fun W => CoSheaf.res_surjective W M)).qiso_intoRsections
    (degreeSheaf_bounded _)).comp (toGlobal_qiso X M)

theorem fromConstant_qiso [StronglyLocallyContractibleSpace X] : (fromConstant X M).Qiso :=
  (augmentation_qiso X M).rg

variable [MetrizableSpace X] [StronglyLocallyContractibleSpace X]

/-- Cubical Betti cohomology computed by the old constant Godement complex. -/
def equiv (i : ℤ) : (Sing.Betti X M).slice i ≃+ (constant X M).Rsections.H i :=
  (degreeEquiv (Co X M) i).symm.trans
    ((AddEquiv.ofBijective _ (toMiddle_qiso X M i)).trans
      (AddEquiv.ofBijective _ (fromConstant_qiso X M i)).symm)

theorem equiv_eq (i : ℤ) (u : (Sing.Betti X M).slice i) :
    (fromConstant X M).H i (equiv X M i u) =
      (toMiddle X M).H i ((degreeEquiv (Co X M) i).symm u) :=
  (AddEquiv.ofBijective _ (fromConstant_qiso X M i)).apply_symm_apply _

end Cubical
end AbsoluteHodge.Bridge
