module
public import Bridge.DyadicStrip

/-! A cohomology class on the central fiber determines a unique germ on the strip. -/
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

structure Patch (R : Type) [Ring R] (i : ℤ) where
  dom : Set A.strip
  op : IsOpen dom
  inside : ∀ x, Paired.fiberIncl A.line (F₀) (A.linePoint 0) x ∈ dom
  v : cohom R dom i

variable {R : Type} [Ring R] {i : ℤ}

namespace Patch
variable {A} (p : Patch A R i)

def origin : cohom R ((F₀).pt c₀) i :=
  pullH R (Paired.localIncl A.line (F₀) (A.linePoint 0) p.inside) i p.v

def atMark {z : ℂ} (h : A.covers p.dom z) :
    cohom R ((Q₀).main.pt ((C₀).W.seat (A.pin z))) i :=
  pullH R (A.restrictAt h) i p.v

theorem near : ∀ᶠ z in J₀, A.covers p.dom z := by
  obtain ⟨r,pos,_,h⟩ := A.cover_sector p.op p.inside
  exact (near_sector pos).mono h

abbrev plus (s : Patch A R i) : Patch A R i where
  dom := p.dom ∩ s.dom
  op := p.op.inter s.op
  inside x := ⟨p.inside x,s.inside x⟩
  v := pullH R (subIncl inter_subset_left) i p.v +
       pullH R (subIncl inter_subset_right) i s.v

theorem origin_plus (s : Patch A R i) : (p.plus s).origin = p.origin + s.origin := by
  simp only [origin,plus]
  erw [map_add,← pullH_comp_apply,← pullH_comp_apply]
  all_goals rfl

theorem atMark_plus (s : Patch A R i) {z : ℂ} (h : A.covers (p.plus s).dom z)
    (k : A.covers p.dom z) (m : A.covers s.dom z) :
    (p.plus s).atMark h = p.atMark k + s.atMark m := by
  unfold atMark
  dsimp only [plus]
  erw [map_add,← pullH_comp_apply,← pullH_comp_apply,
    A.restrict_sub h k inter_subset_left,A.restrict_sub h m inter_subset_right]

variable {B : Type} [Ring B] (α : R →+ B)

def changeCoeff : Patch A B i :=
  ⟨p.dom,p.op,p.inside,(Betti.post p.dom α).H i p.v⟩

theorem origin_change : (p.changeCoeff α).origin =
    (Betti.post _ α).H i p.origin :=
  Cx.square_H_apply (Betti.post_pull α _).symm _

theorem atMark_change {z : ℂ} (h : A.covers p.dom z) :
    (p.changeCoeff α).atMark h = (Betti.post _ α).H i (p.atMark h) :=
  Cx.square_H_apply (Betti.post_pull α _).symm _

theorem same (s : Patch A R i) (eq : p.origin = s.origin) :
    ∀ᶠ z in J₀, ∀ (h : A.covers p.dom z) (k : A.covers s.dom z),
      p.atMark h = s.atMark k := by
  let U := p.dom ∩ s.dom
  have op : IsOpen U := p.op.inter s.op
  have u : U ⊆ p.dom := inter_subset_left
  have v : U ⊆ s.dom := inter_subset_right
  let a : C((F₀).pt c₀,U) := Paired.localIncl A.line (F₀) (A.linePoint 0) (p.plus s).inside
  have emb : IsEmbedding a := by
    have h₁ : IsEmbedding (fun x : U => x.val.val) :=
      IsEmbedding.subtypeVal.comp IsEmbedding.subtypeVal
    exact (IsEmbedding.of_comp_iff h₁).mp IsEmbedding.subtypeVal
  have he : pullH R a i (pullH R (subIncl u) i p.v) =
      pullH R a i (pullH R (subIncl v) i s.v) := by
    rw [← pullH_comp_apply,← pullH_comp_apply]
    exact eq
  obtain ⟨V,ho,t,hv⟩ := Paired.shrink_eq
    ((((F₀).post A.line).bettiRegular (A.H.seat A.H.a)).of_isOpenEmbedding
      op.isOpenEmbedding_subtypeVal) ((F₀).bettiRegular c₀) emb he
  let D := Subtype.val '' V
  have od : IsOpen D := op.isOpenEmbedding_subtypeVal.isOpenMap _ ho
  have hd (x) : Paired.fiberIncl A.line (F₀) (A.linePoint 0) x ∈ D :=
    ⟨a x,t (mem_range_self x),rfl⟩
  obtain ⟨r,pos,_,cov⟩ := A.cover_sector od hd
  filter_upwards [near_sector pos] with z hz h k
  let j := A.restrictAt (cov z hz)
  let l : C(D,V) := ⟨fun y => ⟨y.property.choose,y.property.choose_spec.1⟩,by
    apply IsInducing.subtypeVal.continuous_iff.mpr
    apply IsInducing.subtypeVal.continuous_iff.mpr
    exact continuous_subtype_val.congr fun y => y.property.choose_spec.2.symm⟩
  have fac (G : Set A.strip) (d : U ⊆ G) (e : A.covers G z) :
      (subIncl d).comp ((subVal V).comp (l.comp j)) = A.restrictAt e := by
    apply ContinuousMap.ext
    intro x
    exact Subtype.ext ((j x).property.choose_spec.2.trans
      (Subtype.ext ((A.read_val (cov z hz) x).trans (A.read_val e x).symm)))
  have hh := congrArg (pullH R (l.comp j) i) hv
  rw [← pullH_comp_apply,← pullH_comp_apply,← pullH_comp_apply,← pullH_comp_apply,
    fac _ u h,fac _ v k] at hh
  exact hh
end Patch

theorem sprout (x : cohom R ((F₀).pt c₀) i) : ∃ p : Patch A R i, p.origin = x := by
  let := Tautness.assemblyStep
  let b := Paired.fiberIncl A.line (F₀) (A.linePoint 0)
  have hb : IsEmbedding b := (IsEmbedding.of_comp_iff IsEmbedding.subtypeVal).mp
    IsEmbedding.subtypeVal
  let e := hb.toHomeomorph
  let j : C((F₀).pt c₀,range b) := ⟨e,e.continuous⟩
  let k : C(range b,(F₀).pt c₀) := ⟨e.symm,e.symm.continuous⟩
  obtain ⟨U,op,sub,v,hv⟩ := Tautness.extend
    (((F₀).post A.line).bettiRegular (A.H.seat A.H.a))
    (((F₀).bettiRegular c₀).homeomorph e) (pullH R k i x)
  refine ⟨⟨U,op,fun y => sub (mem_range_self y),v⟩,?_⟩
  have hh := congrArg (pullH R j i) hv
  rw [← pullH_comp_apply,← pullH_comp_apply,
    show k.comp j = ContinuousMap.id _ from
      ContinuousMap.ext e.symm_apply_apply,pullH_id,LinearMap.id_apply] at hh
  exact hh

#print axioms sprout
#print axioms Patch.same
end PencilModel
end AbsoluteHodge.Bridge.Affine.Pencil
