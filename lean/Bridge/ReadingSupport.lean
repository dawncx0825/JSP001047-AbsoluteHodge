module
public import Bridge.ReadingFiber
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

def readSum (x : I × Unit → ℂ) : subH ℂ (G₀).bdry i :=
  ∑ j, atUnit x j • relExtendH ℚ ℂ (subVal (G₀).bdry) i (coordinates M b e y (Pi.single j 1))

theorem read_sum (x : I × Unit → ℂ) :
    pairB (G₀).s ℂ i (G₀).bdryAlg (betti (supportBasis M b e y) (atUnit x)) =
      relPullH ℂ ((G₀).bdryAlg.an (G₀).s) (subVal (G₀).bdry) (.id _) (G₀).bdryRep rfl i
        (readSum M b e y x) := by
  simp only [readSum,betti,Fintype.linearCombination_apply,map_sum,map_smul,
    pairB_castB,supportBasis,Basis.map_apply,Pi.basisFun_apply,LinearEquiv.trans_apply,
    pairB_relB,RelHomeo.pull_apply,relExtendH_relPullH]
  rfl

set_option quotPrecheck false
local notation "q₀" => (W.loc y).toRingHom
local notation "g₀" => Sp.map q₀
local notation "t₀" => Sp.pt (RingHom.id ℂ)

theorem read_cart (x : I × Unit → ℂ) :
    let d := (G₀).bdryAlg.baseChange g₀
    let h := (SFT.comm_baseChange (G₀).bdryAlg g₀).an (afterPt q₀)
    pairB t₀ ℂ i d (supportClass M b e y x) =
      relPullH ℂ _ _ _ _ h i
        (relPullH ℂ ((G₀).bdryAlg.an (G₀).s) (subVal (G₀).bdry) (.id _) (G₀).bdryRep rfl i
          (readSum M b e y x)) := by
  dsimp only [supportClass, relativeLeg]
  erw [Along.pairB_pullB_cart, read_sum]

#print axioms read_sum
#print axioms read_cart
end AbsoluteHodge.Bridge.Affine.Pencil
