module
public import Bridge.ReadingHodge
public import Bridge.ReadingEdge
import OAI.NumberTheory.Transcendence.MumfordTate.Realization.EtGmProof
/-! The actual marked compact cohomology class, at every point of
the base marking space, with both filtrations. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.Affine.Pencil
open AlgebraicGeometry CategoryTheory Matrix Module
open OAI.NumberTheory.Transcendence IteratedPeriods
open PeriodBounds MarkedSystems GeometricFamilies Cell Betti Reading
set_option maxHeartbeats 2200000
set_option synthInstance.maxSize 4096
attribute [local instance] AnRegular.assembled Poincare.assembled
variable {W : Hall} {I : Type} [Fintype I] [DecidableEq I] {i : ℤ}
    (M : AffineCompactification W.A) (b : Marking W I (single M.U) i)
    (e : i = (M.d : ℤ))

open Disk Disk.Shore.Compact Groups
attribute [local instance] ArtinKit.assembled
variable (y : W.Mark)
local notation "G₀" => overMark M y

def supportBasis : Basis I ℚ ((pair (G₀).bdryAlg).HB (G₀).s ℚ i) :=
  (Pi.basisFun ℚ I).map ((coordinates M b e y).trans
    (relB (G₀).s ℚ (G₀).bdryHomeo i))

theorem support_pair (il : i+i = 2*(M.d:ℤ)) (r t : I) :
    dualPairB (G₀).s ℚ (G₀).bdryAlg M.j M.d il (b.b y r) (supportBasis M b e y t) =
      (1 : Matrix I I ℚ) r t := by
  let u := coordinates M b e y (Pi.single t 1)
  have h := ((marked_open_pair M).compactPair (G₀).s).dualPair_shrink il
    (G₀).open_pair (G₀).bdryRep rfl (.id _) rfl (fun _ => .id)
    (classes M b y r) u
  rw [pullH_id] at h
  rw [dualPairB_apply]
  simp only [supportBasis,Basis.map_apply,Pi.basisFun_apply,LinearEquiv.trans_apply,
    pairB_relB,RelHomeo.pull_apply]
  refine h.trans ?_
  change (G₀).middle_dual ℚ e u (classes M b y r) = _
  unfold u
  rw [read_coordinate]
  simp [Pi.single_apply,Matrix.one_apply]


section
variable {a : ℕ}
def supportClass (x : I × Unit → ℂ) :=
  (relativeLeg (G₀).bdryAlg (W.loc y).toRingHom).pullB ℂ i (afterPt (W.loc y).toRingHom)
    (betti (supportBasis M b e y) (atUnit x))

theorem support_filtrations (c : Marking W I (single M.U) M.d)
    (R : HodgeSystem 2 W I) (hr : c.DefinesRail R)
    (ha : 2*(a:ℤ) = (M.d:ℤ)) (x : I × Unit → ℂ) (r : ℤ) :
    let Z := Cell.pair ((G₀).bdryAlg.baseChange (Sp.map (W.loc y).toRingHom))
    (x ∈ ((RankTest.middleTwist R a).dual.fiber y).F r →
      supportClass M c rfl y x ∈ Z.F (RingHom.id ℂ) M.d (r+a)) ∧
    (x ∈ ((RankTest.middleTwist R a).dual.fiber y).W r →
      supportClass M c rfl y x ∈ Z.W (RingHom.id ℂ) ℂ M.d (r+M.d)) := by
  exact dual_read (q := (W.loc y).toRingHom) (u := c.b y)
    (v := supportBasis M c rfl y) (x := x) (r := r)
    (marked_open_pair M) ha (hr.mhs y) (support_pair M c rfl y _)

#print axioms support_pair
#print axioms support_filtrations
end
end AbsoluteHodge.Bridge.Affine.Pencil
