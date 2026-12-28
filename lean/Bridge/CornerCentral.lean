module
public import Bridge.CornerScheme
public import Bridge.DyadicCenter
public import OAI.NumberTheory.Transcendence.Deep.Artin.BETOps

/-! Pull the closed special scheme back to the central fiber of the pencil.
This closed immersion is a homeomorphism on complex points, so the test
of equality obtained by restricting to it is faithful on Betti classes.
This construction does not assume a scheme-theoretically reduced fiber. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.Affine.Pencil
open AlgebraicGeometry CategoryTheory Limits Set Topology
open OAI.NumberTheory.Transcendence IteratedPeriods
open Scheme.Hom Scheme.IdealSheafData Scheme.pt
open PeriodBounds PeriodBounds.MarkedSystems PeriodBounds.GeometricFamilies
open Betti Cell Disk Disk.Shore Polynomial
set_option maxHeartbeats 1800000
attribute [local implicit_reducible] SFT.baseChangeFunctor

variable {W : Hall} {M : AffineCompactification W.A} {a : ℕ} (A : PencilModel W M a)

local notation "S₀" => overMark M W.zero
local notation "Y₀" => ambient (M.baseChange A.F.ψ)
local notation "F₀" => total A.sweep.I
local notation "c₀" => Sp.pt (A.Q.axis 0)
local notation "idC" => Sp.pt (RingHom.id ℂ)

namespace PencilModel
abbrev centralScheme := (F₀).baseChange (Sp.map (A.Q.axis 0))
abbrev centralChart := (F₀).cart (Sp.map (A.Q.axis 0))
abbrev centralOuter := A.centralChart.hom ≫ A.outer

theorem centralOuter_over :
    A.centralOuter ≫ (S₀).total.π = A.centralScheme.π ≫ (S₀).s.hom := by
  have h : (Sp.map (A.Q.axis 0) ≫ Sp.map C) ≫ Sp.map A.F.ψ = (S₀).s.hom := by
    have e := A.axis_fixed 0
    exact congrArg Scheme.pt.hom
      ((congrArg (Sp.map A.F.ψ).pt e).trans (above_center A A.H.a rfl))
  have h₀ : incl A.sweep.I ≫ (family (Y₀)).π = (F₀).π :=
    ((family (Y₀)).closedImm A.sweep.I).over
  have h₁ : projY (Y₀) ≫ (Y₀).π = (family (Y₀)).π ≫ Sp.map C :=
    ((Y₀).cart (Sp.map Polynomial.C)).over
  rw [Category.assoc] at h
  change _ ≫ (ambient M).π = _
  rw [centralOuter,outer,Category.assoc,Category.assoc,Category.assoc,
    (cylinder_square M A.F.ψ).w,← Category.assoc (projY (Y₀)),h₁,
    ← Category.assoc (incl A.sweep.I),← Category.assoc (incl A.sweep.I),h₀,
    ← Category.assoc A.centralChart.hom,← Category.assoc A.centralChart.hom,A.centralChart.over,
    Category.assoc,Category.assoc,h]

abbrev testingIdeal := (S₀).specialIdeal.comap A.centralOuter
abbrev testingScheme := A.centralScheme.closedSub A.testingIdeal
abbrev testingIncl := A.centralScheme.closedImm A.testingIdeal

theorem testing_homeo : IsHomeomorph (A.testingIncl.an idC) := by
  refine isHomeomorph_iff_isEmbedding_surjective.mpr ⟨A.testingIncl.isEmbedding_an _,?_⟩
  intro x
  let y := A.centralChart.an (pt_idC c₀) x
  have hy := (S₀).special_image.ge (A.central_mem y)
  rw [SFT.Hom.range_an,SFT.closedImm_hom,range_subschemeι] at hy
  change x ∈ range (A.testingIncl.an idC)
  rw [SFT.Hom.range_an,SFT.closedImm_hom,range_subschemeι,testingIdeal,support_comap]
  exact hy

abbrev testingMap := A.testingIdeal.subschemeMap (S₀).specialIdeal A.centralOuter
  (le_map_iff_comap_le.mpr le_rfl)

theorem testingMap_imm :
    A.testingMap ≫ (S₀).specialAlg.hom = A.testingIncl.hom ≫ A.centralOuter :=
  subschemeMap_subschemeι ..

theorem testingMap_over :
    A.testingMap ≫ ((S₀).total.closedSub (S₀).specialIdeal).π =
      A.testingScheme.π ≫ (S₀).s.hom := by
  change A.testingMap ≫ (S₀).specialAlg.hom ≫ (S₀).total.π =
    (A.testingIncl.hom ≫ A.centralScheme.π) ≫ _
  rw [← Category.assoc,A.testingMap_imm,Category.assoc,A.centralOuter_over,Category.assoc]

abbrev testSpecial : Along (single A.testingScheme)
    (single ((S₀).total.closedSub (S₀).specialIdeal)) (S₀).s.hom :=
  Along.single _ A.testingMap A.testingMap_over

abbrev testClosed : single A.testingScheme ⟶ A.Q.closedFiber :=
  singleMap A.testingIncl ≫ (mapSingleIso (SFT.baseChangeFunctor (Sp.map (A.Q.axis 0))) (F₀)).inv

theorem testing_rep_at {t : (Sp ℂ).pt ℂ}
    (e : (Sp.map (A.Q.axis 0)).pt t = c₀) (h : (S₀).s.hom.pt t = (S₀).s) :
    (S₀).specialRep.comp (SFT.anAlong (X := A.testingScheme)
        (Y := (S₀).total.closedSub (S₀).specialIdeal) (S₀).s.hom h A.testingMap A.testingMap_over) =
      (A.toSpecial.comp (A.centralChart.an e)).comp (A.testingIncl.an t) := by
  refine ContinuousMap.ext fun x => Subtype.ext (Subtype.ext ?_)
  change (S₀).specialAlg.hom.pt (A.testingMap.pt x.val) =
    A.outer.pt (A.centralChart.hom.pt (A.testingIncl.hom.pt x.val))
  rw [← pt_comp,A.testingMap_imm,centralOuter,pt_comp,pt_comp]

variable (R : Type) [Ring R] (i : ℤ)

private theorem pullB_comp_local {X Y Z : Cell (SchFT ℂ)} {t : (Sp ℂ).pt ℂ}
    (f : X ⟶ Y) (g : Y ⟶ Z) (x : Z.HB t R i) :
    pullB t R i (f ≫ g) x = pullB t R i f (pullB t R i g x) :=
  pullS_comp_apply (SFT.anFunctor t) R i f g x

theorem testClosed_bijective : Function.Bijective (pullB idC R i A.testClosed) := by
  let e := mapSingleIso (SFT.baseChangeFunctor (Sp.map (A.Q.axis 0))) (F₀)
  rw [← (singleB idC R i A.testingScheme).bijective.of_comp_iff']
  refine (congrArg Function.Bijective (funext ?_)).mpr
    ((pullH_bijective R _ A.testing_homeo i).comp
      ((singleB idC R i A.centralScheme).bijective.comp (pullBIso idC R i e.symm).bijective))
  intro x
  change singleB idC R i A.testingScheme (pullB idC R i A.testClosed x) = _
  rw [testClosed,pullB_comp_local,Cell.singleB_pullB] <;> rfl

theorem testClosed_injective : Function.Injective (pullB idC R i A.testClosed) :=
  (A.testClosed_bijective R i).injective

theorem testClosed_ET [ArtinKit] (p : ℕ) [Fact p.Prime] :
    Function.Bijective (pullETX (SFT.forget _) p i A.testClosed) := by
  refine (IsBC.iff_bijective_id _).mp
    ((A.Q.closedFiber.isBaseChange_BET idC p i).isBC.of_comp _ ?_)
  exact (((single A.testingScheme).isBaseChange_BET idC p i).isBC.comp
    ((IsBC.iff_bijective_id _).mpr (A.testClosed_bijective ℚ i))).congr
      rfl (Cell.BET_pullB idC p i A.testClosed)

theorem testClosed_centralHB_at {t : (Sp ℂ).pt ℂ}
    (e : (Sp.map (A.Q.axis 0)).pt t = c₀) (h : (S₀).s.hom.pt t = (S₀).s)
    (x : cohom R (S₀).special i) :
    pullB t R i A.testClosed (((single (F₀)).bc (Sp.map (A.Q.axis 0))).pullB R i e
      ((singleB c₀ R i (F₀)).symm (pullH R A.toSpecial i x))) =
      A.testSpecial.pullB R i h
        ((singleB (S₀).s R i ((S₀).total.closedSub (S₀).specialIdeal)).symm
          (pullH R (S₀).specialRep i x)) := by
  let y := (singleB c₀ R i (F₀)).symm (pullH R A.toSpecial i x)
  have ey : singleB c₀ R i (F₀) y = pullH R A.toSpecial i x := LinearEquiv.apply_symm_apply ..
  apply (singleB t R i A.testingScheme).injective
  rw [testClosed,pullB_comp_local,Cell.singleB_pullB]
  have ee := Along.singleB_pullB_cart R i e A.centralChart y
  rw [centralChart,Along.singleCart_bc,Along.pullB_lcomp,ey] at ee
  refine (congrArg (pullH R (A.testingIncl.an t) i) ee).trans ?_
  rw [testSpecial,Along.singleB_pullB,LinearEquiv.apply_symm_apply,← pullH_comp_apply R (S₀).specialRep,
    A.testing_rep_at e h,pullH_comp_apply,pullH_comp_apply]

theorem testClosed_centralHB (x : cohom R (S₀).special i) :
    pullB idC R i A.testClosed (A.centralHB R i x) =
      A.testSpecial.pullB R i (pt_idC (S₀).s)
        ((singleB (S₀).s R i ((S₀).total.closedSub (S₀).specialIdeal)).symm
          (pullH R (S₀).specialRep i x)) :=
  A.testClosed_centralHB_at R i (pt_idC c₀) (pt_idC (S₀).s) x

#print axioms testing_homeo
#print axioms testClosed_injective
#print axioms testClosed_ET
#print axioms testClosed_centralHB_at
#print axioms testClosed_centralHB
end PencilModel
end AbsoluteHodge.Bridge.Affine.Pencil
