module
public import Bridge.DyadicTower

/-! One integral Betti neighborhood controls every reduction simultaneously. -/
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

open Deep 
variable {i : ℤ}
local notation "Y" => single (F₀)

def closedLeg : (Y).Leg (Arch.toGeomPt c₀) :=
  ⟨(Q₀).closedFiber,(Y).bc (c₀).hom,(Y).isCart_bc _⟩

theorem ordinary_cast {S : Scheme.{0}} (Z : SFT S) (t : S.pt ℂ)
    (R : Type) [CommRing R] (v : (single Z).HB t ℤ i) :
    singleB t R i Z ((single Z).castB t i ℤ R v) =
      (Betti.post _ (algebraMap ℤ R).toAddMonoidHom).H i (singleB t ℤ i Z v) :=
  singleS_postS (SFT.anFunctor t) ℤ (algebraMap ℤ R).toAddMonoidHom v

theorem closed_read (x : (Y).HB c₀ ℤ i) (n : ℕ) :
    A.fromCenter ((Etale.etLiftZ 2 i A.closedLeg x) n) =
      (Betti.post _ (algebraMap ℤ (ZMod (2^n))).toAddMonoidHom).H i
        (singleB c₀ ℤ i (F₀) x) := by
  unfold fromCenter
  erw [ordinary_eq (F₀) c₀,← ordinary_cast]
  apply congrArg (singleB c₀ (ZMod (2^n)) i (F₀))
  refine (relEB_eq (s := c₀) _ _).mpr ?_
  exact ((Q₀).closedFiber.EB_BETZ idC 2 i
    (A.closedLeg.arrow.pullB ℤ i (pt_idC c₀) x) n).trans
      (Etale.cast_leg i A.closedLeg (ZMod (2^n)) x)

variable {z : ℂ} (l : A.stalkAt z)
local notation "t" => A.Q.C.W.seat (A.pin z)
local notation "Z" => A.Q.main

theorem open_read (x : (single (Z)).HB t ℤ i) (n : ℕ) :
    A.readHere l ((Etale.etLiftZ 2 i l x) n) =
      (Betti.post _ (algebraMap ℤ (ZMod (2^n))).toAddMonoidHom).H i
        (singleB t ℤ i (Z) x) := by
  rw [A.readHere_eq]
  change singleB t (ZMod (2^n)) i (Z)
    ((single (Z)).relEB _ _ t (l.stalk _ _ ((Etale.etLiftZ 2 i l x) n))) = _
  erw [Etale.relEB_etLiftZ,ordinary_cast]

theorem integral_compare (p : Patch A ℤ i)
    {r : ℝ} (pos : 0 < r) (small : r ≤ (C₀).r ((D₀).loc (D₀).zero))
    (hd : ∀ z ∈ sector r, A.covers p.dom z) (hz : z ∈ sector r)
    (x : (Y).HB c₀ ℤ i) (hx : p.origin = singleB c₀ ℤ i (F₀) x) :
    (A.specTower l i).lim (Etale.etLiftZ 2 i A.closedLeg x) =
      Etale.etLiftZ 2 i l ((singleB t ℤ i (Z)).symm (p.atMark (hd z hz))) := by
  refine ATower.Lim.ext fun n => (A.read_bij l).injective ?_
  erw [ATower.Hom.lim_apply,A.specTower_f,A.open_read,LinearEquiv.apply_symm_apply]
  let α := (algebraMap ℤ (ZMod (2^n))).toAddMonoidHom
  have ho : (p.changeCoeff α).origin =
      A.fromCenter ((Etale.etLiftZ 2 i A.closedLeg x) n) := by
    rw [Patch.origin_change,hx,A.closed_read]
  refine (A.spec_sector l _ ho pos small hd hz).trans (p.atMark_change α _)

#print axioms integral_compare
end PencilModel
end AbsoluteHodge.Bridge.Affine.Pencil
