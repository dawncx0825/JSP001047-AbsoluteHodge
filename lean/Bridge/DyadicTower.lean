module
public import Bridge.DyadicMove

/-! Additivity and coefficient functoriality of specialization give a single 2-adic tower map. -/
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
attribute [local instance] large_im
variable {w : ℂ} (l : A.stalkAt w) {N : ℕ} [NeZero N] {i : ℤ}

def patchOf (x : (Q₀).closedFiber.Het (ZMod N) i) : Patch A (ZMod N) i :=
  (A.sprout (A.fromCenter x)).choose

theorem patchOf_origin (x : (Q₀).closedFiber.Het (ZMod N) i) :
    (A.patchOf x).origin = A.fromCenter x := (A.sprout (A.fromCenter x)).choose_spec

def specValue (x : (Q₀).closedFiber.Het (ZMod N) i) : l.cell.Het (ZMod N) i :=
  (A.moves_exists l (A.patchOf x)).choose

theorem moves_spec (x : (Q₀).closedFiber.Het (ZMod N) i) :
    A.Moves l (A.patchOf x) (A.specValue l x) :=
  (A.moves_exists l (A.patchOf x)).choose_spec

theorem spec_eq {x : (Q₀).closedFiber.Het (ZMod N) i} (p : Patch A (ZMod N) i)
    (e : p.origin = A.fromCenter x) {v : l.cell.Het (ZMod N) i}
    (hv : A.Moves l p v) : A.specValue l x = v :=
  A.moves_unique l (A.moves_spec l x) hv ((A.patchOf_origin x).trans e.symm)

theorem spec_add (x y : (Q₀).closedFiber.Het (ZMod N) i) :
    A.specValue l (x+y) = A.specValue l x + A.specValue l y := by
  let p := A.patchOf x
  let s := A.patchOf y
  refine A.spec_eq l (p.plus s) ?_ ?_
  · rw [Patch.origin_plus,A.patchOf_origin,A.patchOf_origin]
    exact (map_add (ordinary (F₀) c₀) x y).symm
  filter_upwards [A.moves_spec l x,A.moves_spec l y,(p.plus s).near] with z hx hy h
  obtain ⟨u,hu⟩ := hx
  obtain ⟨v,hv⟩ := hy
  refine ⟨h,fun m => ?_⟩
  rw [map_add,map_add,hu,hv,Patch.atMark_plus p s h u v]

theorem spec_comm {N' : ℕ} [NeZero N'] (α : ZMod N →+ ZMod N')
    (x : (Q₀).closedFiber.Het (ZMod N) i) :
    l.cell.postEX (SFT.forget _) i α (A.specValue l x) =
      A.specValue l ((Q₀).closedFiber.postEX (SFT.forget _) i α x) := by
  symm
  refine A.spec_eq l ((A.patchOf x).changeCoeff α) ?_ ?_
  · rw [Patch.origin_change,A.patchOf_origin]
    exact (ordinary_post (F₀) c₀ α x).symm
  filter_upwards [A.moves_spec l x] with z h
  obtain ⟨u,hu⟩ := h
  refine ⟨u,fun m => ?_⟩
  unfold carry at hu ⊢
  rw [← Etale.LisseCohomology.postEX_transportHet,A.read_post,hu,
    Patch.atMark_change]

def specTower (i : ℤ) : ((Q₀).closedFiber.etTower 2 i).Hom (l.cell.etTower 2 i) where
  f n := AddMonoidHom.mk' (A.specValue (N := 2^n) l) (A.spec_add l)
  comm h := A.spec_comm l ((ATower.base 2).map h)

theorem specTower_f (n : ℕ) (x : (Q₀).closedFiber.Het (ZMod (2^n)) i) :
    (A.specTower l i).f n x = A.specValue l x := rfl

theorem spec_sector {x : (Q₀).closedFiber.Het (ZMod N) i} (p : Patch A (ZMod N) i)
    (e : p.origin = A.fromCenter x)
    {r : ℝ} (pos : 0 < r) (small : r ≤ (C₀).r ((D₀).loc (D₀).zero))
    (hd : ∀ z ∈ sector r, A.covers p.dom z)
    (hw : w ∈ sector r) : A.readHere l (A.specValue l x) = p.atMark (hd w hw) := by
  obtain ⟨v,hv⟩ := (A.read_bij l).surjective (p.atMark (hd w hw))
  rw [A.spec_eq l p e (A.sector_moves l p pos small hd hw l v hv),A.carry_id,hv]

#print axioms specTower
#print axioms spec_sector
end PencilModel
end AbsoluteHodge.Bridge.Affine.Pencil
