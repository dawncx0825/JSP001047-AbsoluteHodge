module
public import Bridge.CubicalComparison

/-! Pullback and coefficient naturality of the cubical Godement zigzag. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.Cubical
open OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate
open OAI.NumberTheory.Transcendence
open Topology TopologicalSpace Opposite

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {M N : Type} [AddCommGroup M] [AddCommGroup N]

theorem squareH {A B C D : Cx} {p : A.Hom B} {q : C.Hom D} {u : A.Hom C} {v : B.Hom D}
    (e : v.comp p = q.comp u) (i : ℤ) (x : A.H i) :
    v.H i (p.H i x) = q.H i (u.H i x) := by
  have h := congrArg (fun f => Cx.Hom.H f i) e
  rw [Cx.Hom.comp_H, Cx.Hom.comp_H] at h
  exact DFunLike.congr_fun h x

theorem equiv_natural [MetrizableSpace X] [StronglyLocallyContractibleSpace X]
    [MetrizableSpace Y] [StronglyLocallyContractibleSpace Y]
    (p : (Sing.Co Y M).Hom (Sing.Co X N))
    (q : (constant Y M).Arrow (constant X N))
    (v : (sheaf Y M).Arrow (sheaf X N))
    (hg : v.global.comp (toGlobal Y M) = (toGlobal X N).comp (degreeMap p))
    (ha : v.comp (augmentation Y M).arrow = (augmentation X N).arrow.comp q)
    (i : ℤ) (x : (Sing.Betti Y M).slice i) :
    equiv X N i (p.Hi i x) = q.rg.H i (equiv Y M i x) := by
  have e₁ : v.rg.comp (fromConstant Y M) = (fromConstant X N).comp q.rg := by
    unfold fromConstant
    rw [← CxSh.Hom.rg_arrow, ← CxSh.Hom.rg_arrow, ← CxSh.Arrow.rg_comp, ha, CxSh.Arrow.rg_comp]
  have e₂ : v.rg.comp (toMiddle Y M) = (toMiddle X N).comp (degreeMap p) := by
    unfold toMiddle
    rw [← Cx.Hom.comp_assoc, ← v.intoRsections, Cx.Hom.comp_assoc, hg, Cx.Hom.comp_assoc]
  have e₃ : (degreeEquiv (Sing.Co X N) i).symm (p.Hi i x) =
      (degreeMap p).H i ((degreeEquiv (Sing.Co Y M) i).symm x) := by
    apply (degreeEquiv (Sing.Co X N) i).injective
    rw [AddEquiv.apply_symm_apply, degree_natural, AddEquiv.apply_symm_apply]
  apply (fromConstant_qiso X N i).injective
  rw [equiv_eq, e₃, ← squareH e₁, equiv_eq, squareH e₂]

variable [MetrizableSpace X] [StronglyLocallyContractibleSpace X]

theorem equiv_pull [MetrizableSpace Y] [StronglyLocallyContractibleSpace Y]
    (f : C(X,Y)) (i : ℤ) (x : (Sing.Betti Y M).slice i) :
    equiv X M i ((Sing.bPull f.continuous M).slice i x) =
      (Betti.sheafPull M f).H i (equiv Y M i x) := by
  refine equiv_natural (Sing.pull f.continuous M) (CxSh.Arrow.const (TopSite.map f) (.id _))
    (degreeArrow (Sing.CoSheaf.pull f M)) ?_ ?_ i x
  · exact Cx.Hom.ext fun j a => CxSh.section_ext fun y _ =>
      Subtype.ext (Sing.CoSheaf.pull_germ (CMap.ofContinuousMap f) y (term (Sing.Co Y M) j a))
  · refine CxSh.Arrow.ext ((Geom.id_comp _).trans (Geom.comp_id _).symm) fun y => ?_
    exact heq_of_eq (Cx.Hom.ext fun _ a =>
      Subtype.ext (Sing.CoSheaf.pull_cnst (CMap.ofContinuousMap f) y (Cx.single.val a)))

theorem equiv_coeff (u : M →+ N) (i : ℤ) (x : (Sing.Betti X M).slice i) :
    equiv X N i ((Sing.bCoeff X u).slice i x) =
      ((Betti.theoryPost u).app (op (TopCat.of X))).H i (equiv X M i x) := by
  let q := (Coeffs.Hom.const topSites (Cx.single.map 0 u)).app (TopCat.of X)
  change _ = q.rg.H i _
  rw [← CxSh.Hom.rg_arrow]
  refine equiv_natural (Sing.coeff X u) q.arrow
    (degreeHom (Sing.CoSheaf.coeff X u)).arrow ?_ ?_ i x
  · exact Cx.Hom.ext fun j a => CxSh.section_ext fun y _ =>
      Subtype.ext (Sing.CoSheaf.coeff_germ u y (term (Sing.Co X M) j a))
  · exact CxSh.Arrow.ext rfl fun y => heq_of_eq (Cx.Hom.ext fun _ a =>
      Subtype.ext (Sing.CoSheaf.coeff_cnst X u y (Cx.single.val a)))

end AbsoluteHodge.Bridge.Cubical
