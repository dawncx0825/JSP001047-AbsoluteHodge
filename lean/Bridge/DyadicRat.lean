module
public import Bridge.DyadicIntegral

/-! Rational comparison by integral generation at the central fiber. No finiteness of arbitrary neighborhoods is needed. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.Affine.Pencil
open AlgebraicGeometry CategoryTheory Limits Filter Set
open OAI.NumberTheory.Transcendence IteratedPeriods
open Scheme.Hom LineBundle Scheme.IdealSheafData
open PeriodBounds PeriodBounds.MarkedSystems PeriodBounds.GeometricFamilies Puiseux
open Betti Disk Disk.Shore Cell
open Topology Scheme.pt Polynomial Analytic
attribute [local instance] AnRegular.assembled ZigComparison.assembled ArtinKit.assembled Ramified.clockAlg
set_option maxHeartbeats 2200000

variable {W : Hall} {M : AffineCompactification W.A} {a : ℕ}
    (A : PencilModel W M a)
local notation "S₀" => overMark M W.zero
local notation "Q₀" => A.Q
local notation "Y₀" => ambient (M.baseChange A.F.ψ)
local notation "F₀" => total A.sweep.I
local notation "c₀" => Sp.pt (A.Q.axis 0)
local notation "idC" => Sp.pt (RingHom.id ℂ)
local notation "D₀" => A.Q.H
local notation "C₀" => A.Q.C
local notation "T₀" => A.Q.T
local notation "H₀" => A.Q.rail.toDefinesArithmeticTransport.ready
local notation "J₀" => comap Complex.im atTop
namespace PencilModel

variable {i : ℤ}

abbrev Patch.scale {A : PencilModel W M a} (p : Patch A ℚ i) (r : ℚ) : Patch A ℚ i :=
  ⟨p.dom,p.op,p.inside,r • p.v⟩

theorem Patch.origin_scale {A : PencilModel W M a} (p : Patch A ℚ i) (r : ℚ) :
    (p.scale r).origin = r • p.origin := by
  simp only [origin,scale,map_smul]
  rfl

theorem Patch.atMark_scale {A : PencilModel W M a} (p : Patch A ℚ i) (r : ℚ)
    {z : ℂ} (h : A.covers p.dom z) : (p.scale r).atMark h = r • p.atMark h := by
  simp only [atMark,scale,map_smul]

local notation "Y" => single (F₀)
local notation "Z" => A.Q.main

def Compared (x : (Y).HB c₀ ℚ i) (p : Patch A ℚ i) : Prop :=
  ∀ᶠ z in J₀, ∀ (h : A.covers p.dom z) (l : A.stalkAt z),
    (A.specTower l i).rat (A.closedLeg.arrow.etLift 2 i (pt_idC c₀) x) =
      l.arrow.etLift 2 i (pt_idC ((C₀).W.seat (A.pin z)))
        ((singleB ((C₀).W.seat (A.pin z)) ℚ i (Z)).symm (p.atMark h))

theorem integral_rat (x : (Y).HB c₀ ℤ i) :
    ∃ p : Patch A ℚ i,
      p.origin = singleB c₀ ℚ i (F₀) ((Y).castB c₀ i ℤ ℚ x) ∧
      A.Compared ((Y).castB c₀ i ℤ ℚ x) p := by
  obtain ⟨p,e⟩ := A.sprout (singleB c₀ ℤ i (F₀) x)
  let α := (algebraMap ℤ ℚ).toAddMonoidHom
  refine ⟨p.changeCoeff α,?_,?_⟩
  · rw [Patch.origin_change,e,ordinary_cast]
  obtain ⟨r,pos,small,hd⟩ := A.cover_sector p.op p.inside
  filter_upwards [near_sector pos] with z hz h l
  let t := (C₀).W.seat (A.pin z)
  let u := (singleB t ℤ i (Z)).symm (p.atMark (hd z hz))
  have hv : (singleB t ℚ i (Z)).symm ((p.changeCoeff α).atMark h) =
      (single (Z)).castB t i ℤ ℚ u := by
    apply (singleB t ℚ i (Z)).injective
    erw [LinearEquiv.apply_symm_apply,ordinary_cast,p.atMark_change α (hd z hz)]
    unfold u
    rw [LinearEquiv.apply_symm_apply]
  erw [hv,Etale.cast_etLift,Etale.cast_etLift,Deep.ATower.Hom.rat_toRat,
    A.integral_compare l p pos small hd hz x e]

theorem exists_compared (x : (Y).HB c₀ ℚ i) :
    ∃ p : Patch A ℚ i, p.origin = singleB c₀ ℚ i (F₀) x ∧ A.Compared x p := by
  induction x using ((Y).isBaseChange_castB c₀ i ℤ ℚ).inductionOn with
  | tmul v => exact A.integral_rat v
  | add x y hx hy =>
    obtain ⟨p,pe,ph⟩ := hx
    obtain ⟨s,se,sh⟩ := hy
    refine ⟨p.plus s,by rw [Patch.origin_plus,pe,se,map_add],?_⟩
    filter_upwards [ph,sh,p.near,s.near] with z hp hs u v h l
    erw [Patch.atMark_plus p s h u v,map_add,map_add,map_add,map_add,hp u l,hs v l]
  | smul r x hx =>
    obtain ⟨p,pe,ph⟩ := hx
    refine ⟨p.scale r,by rw [Patch.origin_scale,pe,map_smul],?_⟩
    filter_upwards [ph] with z hp h l
    erw [Patch.atMark_scale p r h,map_smulₛₗ (A.closedLeg.arrow.etLift 2 i (pt_idC c₀)),
      map_smul (A.specTower l i).rat,
      map_smul (singleB ((C₀).W.seat (A.pin z)) ℚ i (Z)).symm,
      map_smulₛₗ (l.arrow.etLift 2 i (pt_idC ((C₀).W.seat (A.pin z)))),hp h l]

theorem rational_compare (x : (Y).HB c₀ ℚ i) (p : Patch A ℚ i)
    (e : p.origin = singleB c₀ ℚ i (F₀) x) : A.Compared x p := by
  obtain ⟨s,se,sh⟩ := A.exists_compared x
  filter_upwards [sh,s.near,s.same p (se.trans e.symm)] with z hs u he h l
  rw [← he u h]
  exact hs u l

#print axioms rational_compare
end PencilModel
end AbsoluteHodge.Bridge.Affine.Pencil
