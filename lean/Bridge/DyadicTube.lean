module
public import Bridge.DyadicRat
public import Bridge.DyadicExchange

/-! Specialization of the actual tubular map, before the Tate twist and primitive quotient. -/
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

open Disk.Layers.Front
variable {i : ℤ}

abbrev tubePatch (N : Nearby.Extension (overMark M W.zero).special i)
    (v : cohom ℚ (S₀).special i) : Patch A ℚ i where
  dom := A.stripTube N
  op := N.op.preimage A.toOuter.continuous
  inside := A.central_inside N
  v := pullH ℚ (A.tubeRead N) i (N.map v)

theorem tubePatch_origin (N : Nearby.Extension (overMark M W.zero).special i)
    (v : cohom ℚ (S₀).special i) :
    (A.tubePatch N v).origin = pullH ℚ A.toSpecial i v := by
  simp only [tubePatch,Patch.origin,← pullH_comp_apply]
  erw [A.tube_origin,pullH_comp_apply,N.back]
  all_goals rfl

theorem tubePatch_at (N : Nearby.Extension (overMark M W.zero).special i)
    (v : cohom ℚ (S₀).special i) {z : ℂ}
    (h : A.covers (A.tubePatch N v).dom z) (k : portion (Q₀).main (tubeDomain A N) (A.pin z)) :
    (A.tubePatch N v).atMark h =
      pullH ℚ (toPortion k) i (pullH ℚ (inTube A N) i (N.map v)) := by
  simp only [tubePatch,Patch.atMark,← pullH_comp_apply]
  rw [A.tube_square N h k]

local notation "Z" => A.Q.main
local notation "m₀" => A.Q.m
variable (N : Nearby.Extension (overMark M W.zero).special M.d)

theorem tube_compare (v : cohom ℚ (S₀).special M.d) :
    ∀ᶠ z in J₀, ∀ (k : portion (Q₀).main (tubeDomain A N) (A.pin z)) (l : A.stalkAt z),
      (A.specTower l M.d).rat (A.centralET M.d v) =
        l.arrow.etLift 2 M.d (pt_idC ((C₀).W.seat (A.pin z)))
          ((singleB ((C₀).W.seat (A.pin z)) ℚ M.d (Z)).symm
            (pullH ℚ (toPortion k) M.d (pullH ℚ (inTube A N) M.d (N.map v)))) := by
  let p := A.tubePatch N v
  let x := (singleB c₀ ℚ M.d (F₀)).symm (pullH ℚ A.toSpecial M.d v)
  have e : p.origin = singleB c₀ ℚ M.d (F₀) x :=
    (A.tubePatch_origin N v).trans ((singleB c₀ ℚ M.d (F₀)).apply_symm_apply _).symm
  filter_upwards [A.rational_compare x p e,p.near] with z h u k l
  rw [← A.tubePatch_at N v u k]
  exact h u l

theorem marked_sum {z : ℂ} (l : A.stalkAt z)
    (x : cohom ℚ ((Z).pt ((C₀).W.seat (A.pin z))) M.d) :
    l.arrow.etLift 2 M.d (pt_idC ((C₀).W.seat (A.pin z)))
      ((singleB ((C₀).W.seat (A.pin z)) ℚ M.d (Z)).symm x) =
      ∑ j, algebraMap ℚ ℚ_[2] ((readFiber (m₀) (A.pen z)).symm x j) • (m₀).et 2 (A.pen z) l j := by
  let t := (C₀).W.seat (A.pin z)
  let b := (m₀).b (A.pen z)
  let y := (singleB t ℚ M.d (Z)).symm x
  change l.arrow.etLift 2 M.d (pt_idC t) y = ∑ j,
    algebraMap ℚ ℚ_[2] (b.equivFun y j) • l.arrow.etLift 2 M.d (pt_idC t) (b j)
  conv => lhs; rw [← b.sum_repr y]
  simp only [map_sum,map_smulₛₗ,Module.Basis.equivFun_apply]

theorem tube_columns (v : cohom ℚ (S₀).special M.d) :
    ∀ᶠ z in J₀, ∀ (k : portion (Q₀).main (tubeDomain A N) (A.pin z)) (l : A.stalkAt z),
      (A.specTower l M.d).rat (A.centralET M.d v) =
        ∑ j, algebraMap ℚ ℚ_[2] (specializeAt A N (x := A.pen z) k v (j,())) •
          (m₀).et 2 (A.pen z) l j := by
  filter_upwards [A.tube_compare N v] with z hz k l
  exact (hz k l).trans (A.marked_sum l _)

#print axioms tube_columns
end PencilModel
end AbsoluteHodge.Bridge.Affine.Pencil
