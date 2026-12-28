module
public import Bridge.DyadicGerm
import OAI.NumberTheory.Transcendence.Deep.Artin.EBOps

/-! Constant finite-coefficient readings after transport to one fixed leg. -/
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

theorem walk_mul {H : Hall} (s t u : H.Mark) :
    (walk s t).trans (walk t u) = walk s u := by
  let a := Path.Homotopic.Quotient.mk (PathConnectedSpace.somePath s t)
  let b := Path.Homotopic.Quotient.mk (PathConnectedSpace.somePath t u)
  rw [walk_eq a,walk_eq b,walk_eq (a.trans b),← H.sail_trans]
  simp

section Read
variable {S : Scheme.{0}} (Y : SFT S) (t : S.pt ℂ)
    {R B : Type} [Ring R] [Ring B] {i : ℤ}

def ordinary : ((single Y).bch t.hom).Het R i →+ cohom R (Y.pt t) i :=
  (singleB t R i Y).toLinearMap.toAddMonoidHom.comp
    ((((single Y).isCart_bc _).pullBEquiv R i (pt_idC t)).symm.toLinearMap.toAddMonoidHom.comp
      (((single Y).bch t.hom).EB idC R i))

theorem ordinary_eq (v : ((single Y).bch t.hom).Het R i) :
    ordinary Y t v = singleB t R i Y ((single Y).relEB R i t v) := by
  let e := ((single Y).isCart_bc t.hom).pullBEquiv R i (pt_idC t)
  change singleB t R i Y (e.symm (((single Y).bch t.hom).EB idC R i v)) = _
  apply congrArg (singleB t R i Y)
  symm
  exact (relEB_eq ..).mpr (e.apply_symm_apply _).symm

theorem ordinary_post (α : R →+ B) (v : ((single Y).bch t.hom).Het R i) :
    ordinary Y t (((single Y).bch t.hom).postEX (SFT.forget _) i α v) =
      (Betti.post _ α).H i (ordinary Y t v) := by
  have hh : (single Y).relEB B i t (((single Y).bch t.hom).postEX (SFT.forget _) i α v) =
      (single Y).postS (SFT.anFunctor t) i α ((single Y).relEB R i t v) := by
    rw [relEB_eq,Cell.EB_post,← Along.postS_pullB]
    exact congrArg (((single Y).bch t.hom).postS (SFT.anFunctor idC) i α)
      ((relEB_eq ..).mp rfl)
  rw [ordinary_eq,ordinary_eq,hh]
  exact singleS_postS (SFT.anFunctor t) R α _

end Read

variable {w z : ℂ} (l : A.stalkAt w) {N : ℕ} [NeZero N] {i : ℤ}
abbrev fromCenter (x : (Q₀).closedFiber.Het (ZMod N) i) := ordinary (F₀) c₀ x

def carry (m : A.stalkAt z) :
    l.cell.Het (ZMod N) i ≃ₗ[ZMod N] m.cell.Het (ZMod N) i :=
  (H₀).transportHet N i l m (walk (A.pen w) (A.pen z))

theorem carry_mul (m : A.stalkAt z) {t : ℂ} (n : A.stalkAt t) (v : l.cell.Het (ZMod N) i) :
    A.carry m n (A.carry l m v) = A.carry l n v := by
  unfold carry
  rw [← Etale.LisseCohomology.transportHet_trans_apply,walk_mul]

theorem carry_id (v : l.cell.Het (ZMod N) i) : A.carry l l v = v := by
  unfold carry
  rw [walk_self,Etale.LisseCohomology.transportHet_refl]
  rfl

def readHere : l.cell.Het (ZMod N) i →+ cohom (ZMod N) ((Q₀).main.pt ((C₀).W.seat (A.pin w))) i :=
  (ordinary (Q₀).main ((C₀).W.seat (A.pin w))).comp
    (l.stalk (ZMod N) i).toLinearMap.toAddMonoidHom

theorem readHere_eq (x : l.cell.Het (ZMod N) i) :
    A.readHere l x = finiteRead (y := A.pen w) l x :=
  ordinary_eq (Q₀).main ((C₀).W.seat (A.pin w)) (l.stalk (ZMod N) i x)

theorem read_bij : Function.Bijective (A.readHere (N := N) (i := i) l) := by
  rw [show ⇑(A.readHere (N := N) (i := i) l) =
    finiteRead (N := N) (i := i) (y := A.pen w) l from funext (A.readHere_eq l)]
  exact bijective_finiteRead (y := A.pen w) l

theorem read_post {N' : ℕ} [NeZero N'] (α : ZMod N →+ ZMod N') (x : l.cell.Het (ZMod N) i) :
    A.readHere l (l.cell.postEX (SFT.forget _) i α x) =
      (Betti.post _ α).H i (A.readHere l x) := by
  change ordinary (Q₀).main ((C₀).W.seat (A.pin w))
    (l.stalk (ZMod N') i (l.cell.postEX (SFT.forget _) i α x)) = _
  rw [← l.postEX_stalk,ordinary_post]
  rfl

def Moves (p : Patch A (ZMod N) i) (v : l.cell.Het (ZMod N) i) : Prop :=
  ∀ᶠ z in J₀, ∃ h : A.covers p.dom z, ∀ m : A.stalkAt z,
    A.readHere m (A.carry l m v) = p.atMark h

theorem sector_moves (p : Patch A (ZMod N) i)
    {r : ℝ} (pos : 0 < r) (small : r ≤ (C₀).r ((D₀).loc (D₀).zero))
    (hd : ∀ z ∈ sector r, A.covers p.dom z)
    (hz : z ∈ sector r) (m : A.stalkAt z) (v : m.cell.Het (ZMod N) i)
    (e : A.readHere m v = p.atMark (hd z hz)) : A.Moves l p (A.carry m l v) := by
  filter_upwards [near_sector pos] with t ht
  refine ⟨hd t ht,fun n => ?_⟩
  rw [A.carry_mul]
  let u := pullH (ZMod N) (A.readPart p.dom) i p.v
  have h := sector_read (T₀) (Q₀).admissible.2 (H₀) pos small hd hz ht m n u v
  unfold u at h
  rw [← pullH_comp_apply,← pullH_comp_apply] at h
  rw [A.readHere_eq] at e ⊢
  exact h e

theorem moves_exists (p : Patch A (ZMod N) i) : ∃ v, A.Moves l p v := by
  have := large_im
  obtain ⟨r,pos,small,hd⟩ := A.cover_sector p.op p.inside
  obtain ⟨z,hz⟩ := (near_sector pos).exists
  let m := A.defaultLeg z
  obtain ⟨v,hv⟩ := (A.read_bij m).surjective (p.atMark (hd z hz))
  exact ⟨_,A.sector_moves l p pos small hd hz m v hv⟩

theorem moves_unique {p s : Patch A (ZMod N) i} {v u : l.cell.Het (ZMod N) i}
    (h : A.Moves l p v) (k : A.Moves l s u) (e : p.origin = s.origin) : v = u := by
  have := large_im
  obtain ⟨z,⟨hp,hv⟩,⟨hs,hu⟩,eq⟩ := (h.and (k.and (p.same s e))).exists
  let m := A.defaultLeg z
  exact (A.carry l m).injective ((A.read_bij m).injective
    ((hv m).trans ((eq hp hs).trans (hu m).symm)))

#print axioms ordinary_post
#print axioms moves_exists
#print axioms moves_unique
end PencilModel
end AbsoluteHodge.Bridge.Affine.Pencil
