module
public import Bridge.CubicalNatural
public import Bridge.EtaleDegreeTheory
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.BettiTheory
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Fibered

/-! The cubical comparison as a zigzag of contravariant chain-level functors,
including its compatibility with the maps from the coefficient complex. -/

@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.Cubical
open OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate
open OAI.NumberTheory.Transcendence
open CategoryTheory Topology TopologicalSpace Opposite

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
  (M : Type) [AddCommGroup M]

/-- The cubical cochain sheaves over the diagram of all topological spaces. -/
def coeffs : Coeffs topSites where
  obj X := sheaf X M
  move f := (degreeArrow (Sing.CoSheaf.pull (CMap.ofContinuousMap f.hom) M)).hom
  move_id X := by
    refine CxSh.Arrow.ext (topSites.map_id X) fun x => heq_of_eq ?_
    change degreeMap ((Sing.CoSheaf.pull (.id X) M) x) = Cx.Hom.id _
    rw [Sing.CoSheaf.pull_id]
    exact degreeMap_id _
  move_comp f g := by
    refine CxSh.Arrow.ext (topSites.map_comp f g) fun x => heq_of_eq ?_
    exact Cx.Hom.ext fun _ a => Subtype.ext
      (Sing.CoSheaf.pull_pull (CMap.ofContinuousMap f.hom)
        (CMap.ofContinuousMap g.hom) x _).symm

abbrev middle := (coeffs M).Rsections

theorem toGlobal_pull (f : C(X,Y)) :
    (degreeArrow (Sing.CoSheaf.pull (CMap.ofContinuousMap f) M)).global.comp
      (toGlobal Y M) = (toGlobal X M).comp (degreeMap (Sing.pull f.continuous M)) :=
  Cx.Hom.ext fun j a => CxSh.section_ext fun y _ =>
    Subtype.ext (Sing.CoSheaf.pull_germ (CMap.ofContinuousMap f) y (term (Sing.Co Y M) j a))

theorem augmentation_pull (f : C(X,Y)) :
    (degreeArrow (Sing.CoSheaf.pull (CMap.ofContinuousMap f) M)).comp
      (augmentation Y M).arrow =
    (augmentation X M).arrow.comp (CxSh.Arrow.const (TopSite.map f) (.id _)) := by
  refine CxSh.Arrow.ext ((Geom.id_comp _).trans (Geom.comp_id _).symm) fun y => ?_
  exact heq_of_eq (Cx.Hom.ext fun _ a =>
    Subtype.ext (Sing.CoSheaf.pull_cnst (CMap.ofContinuousMap f) y (Cx.single.val a)))

theorem toMiddle_pull (f : C(X,Y)) :
    (degreeArrow (Sing.CoSheaf.pull (CMap.ofContinuousMap f) M)).rg.comp
      (toMiddle Y M) = (toMiddle X M).comp (degreeMap (Sing.pull f.continuous M)) := by
  unfold toMiddle
  rw [← Cx.Hom.comp_assoc, ← CxSh.Arrow.intoRsections, Cx.Hom.comp_assoc,
    toGlobal_pull, Cx.Hom.comp_assoc]

theorem fromConstant_pull (f : C(X,Y)) :
    (degreeArrow (Sing.CoSheaf.pull (CMap.ofContinuousMap f) M)).rg.comp
      (fromConstant Y M) = (fromConstant X M).comp (Betti.sheafPull M f) := by
  unfold fromConstant
  rw [← CxSh.Hom.rg_arrow, ← CxSh.Hom.rg_arrow, ← CxSh.Arrow.rg_comp,
    augmentation_pull, CxSh.Arrow.rg_comp]

def toMiddleNat : Cx.NatX (degreeTheory (Sing M)) (middle M) where
  app X := toMiddle X.unop M
  naturality f := toMiddle_pull M f.unop.hom

def fromConstantNat : Cx.NatX (Betti.sheafTheory M) (middle M) where
  app X := fromConstant X.unop M
  naturality f := fromConstant_pull M f.unop.hom

variable (X) in
/-- Constant cubical cochains in the integer-indexed complex. -/
def cubicalUnit : (Cx.single 0 M).Hom (degree (Sing.Co X M)) :=
  (degreeMap (DG.ofSingle _ 0 (Sing.cnst X M)
    (Sing.deg_cnst X) (Sing.cycle_cnst X))).comp (degreeSingle M)

theorem cubicalUnit_pull (f : C(X,Y)) :
    (degreeMap (Sing.pull f.continuous M)).comp (cubicalUnit Y M) = cubicalUnit X M :=
  Cx.Hom.ext fun _ a => Subtype.ext (Sing.pull_cnst f.continuous (Cx.single.val a))

variable (X) in
theorem toMiddle_constants :
    (toMiddle X M).comp (cubicalUnit X M) =
      (fromConstant X M).comp (Betti.coeffUnit (TopSite X) (Cx.single 0 M)) := by
  unfold toMiddle fromConstant Betti.coeffUnit
  rw [← Cx.Hom.comp_assoc (augmentation X M).rg, ← CxSh.Hom.intoRsections,
    Cx.Hom.comp_assoc, Cx.Hom.comp_assoc]
  exact congrArg (Cx.Hom.comp (sheaf X M).intoRsections)
    (Cx.Hom.ext fun _ a => CxSh.section_ext fun y _ =>
      Subtype.ext (Sing.CoSheaf.cnst_apply y (Cx.single.val a)).symm)

theorem middle_ge (X : TopCat.{0}ᵒᵖ) : ((middle M).obj X).IsGE 0 :=
  CxSh.IsGE.Rsections (fun x => degree_isGE (Sing.CoSheaf.ge X.unop M x))

theorem sheafTheory_ge (X : TopCat.{0}ᵒᵖ) :
    ((Betti.sheafTheory M).obj X).IsGE 0 :=
  CxSh.IsGE.Rsections (fun _ => Cx.single.isGE)

section Points
variable {k : Type} [CommRing k] (σ : k →+* ℂ)

abbrev middleQP := (QP.ptFunctor σ).op ⋙ middle M
abbrev constantQP := (QP.ptFunctor σ).op ⋙ Betti.sheafTheory M

def toMiddleQP :
    Cx.NatX (degreeTheory ((Sing M).pre (QP.ptFunctor σ))) (middleQP M σ) :=
  (toMiddleNat M).whisker (QP.ptFunctor σ).op

def fromConstantQP : Cx.NatX (constantQP M σ) (middleQP M σ) :=
  (fromConstantNat M).whisker (QP.ptFunctor σ).op

theorem toMiddleQP_qiso (Z : QP k) : ((toMiddleQP M σ).app (op Z)).Qiso :=
  toMiddle_qiso (Z.pt σ) M

theorem fromConstantQP_qiso (Z : QP k) : ((fromConstantQP M σ).app (op Z)).Qiso :=
  fromConstant_qiso (Z.pt σ) M

theorem toMiddleQP_isQiso : (toMiddleQP M σ).Qiso :=
  fun Z => toMiddleQP_qiso M σ Z.unop

theorem fromConstantQP_isQiso : (fromConstantQP M σ).Qiso :=
  fun Z => fromConstantQP_qiso M σ Z.unop

theorem middleQP_ge (Z : QP k) : ((totalTheory (middleQP M σ)).obj Z).GE 0 :=
  total_ge (middle_ge M (op (Z.pt σ)))

theorem constantQP_ge (Z : QP k) : ((totalTheory (constantQP M σ)).obj Z).GE 0 :=
  total_ge (sheafTheory_ge M (op (Z.pt σ)))

/-- The Plate morphism from cubical cochains with their original grading. -/
def toMiddleTheory :
    ((Sing M).pre (QP.ptFunctor σ)).Hom (totalTheory (middleQP M σ)) :=
  (totalTheoryMap (toMiddleQP M σ)).comp
    (totalExpandTheory ((Sing M).pre (QP.ptFunctor σ)))

theorem toMiddleTheory_qi (Z : QP k) : ((toMiddleTheory M σ).app Z).QI :=
  ((totalTheoryMap_qiso_iff _ Z).mpr (toMiddleQP_qiso M σ Z)).comp
    (DG.Hom.qi_of_bijective _ ((totalCollapse (Sing.Co (Z.pt σ) M)).bijective_inverse
      (totalCollapse_bijective _)))

/-- On a homogeneous cochain the map is the original Godement comparison. -/
theorem toMiddleTheory_apply (Z : QP k) (i : ℤ)
    (x : (degree (Sing.Co (Z.pt σ) M)).E i) :
    (toMiddleTheory M σ).app Z (term (Sing.Co (Z.pt σ) M) i x) =
      totalIncl (sheaf (Z.pt σ) M).Rsections i ((toMiddle (Z.pt σ) M).f i x) := by
  let A := Sing.Co (Z.pt σ) M
  have h : (totalCollapse A).inverse₀ (totalCollapse_bijective _) (term A i x) =
      totalIncl (degree A) i x := by
    rw [← totalCollapse_incl A i x, DG.Hom.inverse₀_apply]
  exact (congrArg (totalMap (toMiddle (Z.pt σ) M)) h).trans (totalMap_incl _ _ _)

theorem toMiddleTheory_cnst (Z : QP k) (a : M) :
    (toMiddleTheory M σ).app Z (Sing.cnst (Z.pt σ) M a) =
      (totalTheoryMap (fromConstantQP M σ)).app Z
        (totalIncl (constant (Z.pt σ) M).Rsections 0
          ((Betti.coeffUnit (TopSite (Z.pt σ)) (Cx.single 0 M)).f 0 (Cx.single.mk 0 a))) := by
  let x := (cubicalUnit (Z.pt σ) M).f 0 (Cx.single.mk 0 a)
  have h := congrArg (fun p => Cx.Hom.f p 0 (Cx.single.mk 0 a))
    (toMiddle_constants (Z.pt σ) M)
  exact (toMiddleTheory_apply M σ Z 0 x).trans
    ((congrArg (totalIncl (sheaf (Z.pt σ) M).Rsections 0) h).trans
      (totalMap_incl (fromConstant (Z.pt σ) M) _ _).symm)

end Points

theorem totalExpand_Hi (A : DG) (i : ℤ) (x : A.Hi i) :
    ((totalCollapse A).inverse₀ (totalCollapse_bijective _)).Hi i x =
      totalEquiv (degree A) i ((degreeEquiv A i).symm x) := by
  apply (((totalCollapse A).qi_iff_Hi).mp (totalCollapse_qi A) i).injective
  rw [totalCollapse_Hi, AddEquiv.apply_symm_apply]
  have h : (totalCollapse A).comp ((totalCollapse A).inverse₀
      (totalCollapse_bijective _)) = A.id :=
    DG.Hom.ext ((totalCollapse A).apply_inverse₀ _)
  apply Subtype.ext
  rw [DG.Hom.coe_Hi, DG.Hom.coe_Hi]
  exact DFunLike.congr_fun ((DG.Hom.H_comp _ _).symm.trans
    ((congrArg DG.Hom.H h).trans (DG.Hom.H_id _))) _

section
variable {k : Type} [CommRing k] (σ : k →+* ℂ)

/-- On cohomology this cospan recovers the previously constructed cubical comparison. -/
theorem toMiddleTheory_Hi (Z : QP k) (i : ℤ) (x : (Sing.Betti (Z.pt σ) M).slice i) :
    ((toMiddleTheory M σ).app Z).Hi i x =
      ((totalTheoryMap (fromConstantQP M σ)).app Z).Hi i
        (totalEquiv (constant (Z.pt σ) M).Rsections i (equiv (Z.pt σ) M i x)) := by
  let A := Sing.Co (Z.pt σ) M
  let f := totalMap (toMiddle (Z.pt σ) M)
  let g := (totalCollapse A).inverse₀ (totalCollapse_bijective _)
  have h : (f.comp g).Hi i x = f.Hi i (g.Hi i x) :=
    Subtype.ext (DFunLike.congr_fun (DG.Hom.H_comp f g) x.val)
  refine h.trans ?_
  unfold f g A
  rw [totalExpand_Hi, ← total_natural, ← equiv_eq]
  exact total_natural _ _ _

end
end AbsoluteHodge.Bridge.Cubical
