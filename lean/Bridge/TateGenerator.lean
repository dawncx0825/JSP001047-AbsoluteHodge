module
public import Bridge.TateGround
import OAI.NumberTheory.Transcendence.Geo.Deligne.HodgeOps
public import OAI.NumberTheory.Transcendence.MumfordTate.Realization.EtGmProof
import OAI.NumberTheory.Transcendence.PeriodSystems.TateCharacter
import OAI.NumberTheory.Transcendence.MumfordTate.Realization.ArchTate
import OAI.NumberTheory.Transcendence.PeriodBounds.GeometricFamilies.Marking.Frames
import OAI.NumberTheory.Transcendence.PeriodBounds.GeometricFamilies.VariationProofs
import OAI.NumberTheory.Transcendence.PeriodBounds.GeometricFamilies.CohomologyProofs
import OAI.NumberTheory.Transcendence.Geo.Smooth.Criterion
import OAI.NumberTheory.Transcendence.Geo.Deligne.Density
import ComparisonBridge.Full
import OAI.NumberTheory.Transcendence.PeriodBounds.GeometricFamilies.FunctorialityProofs
import OAI.NumberTheory.Transcendence.PeriodBounds.GeometricFamilies.GeneratorsProofs

@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.RankTest.Tate
open AlgebraicGeometry CategoryTheory
open OAI.NumberTheory.Transcendence Groups PeriodBounds MarkedSystems GeometricFamilies
open Disk AbsoluteHodge.Bridge.Affine
set_option maxHeartbeats 2800000
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 300000

open Cell Module Matrix MumfordTate Arith.Local
variable {K : IntermediateField ℚ ℂ} [FiniteDimensional ℚ K]
local notation "N" => numberPoint K
local notation "o" => Hall.zero (numberPoint K)

open CategoryTheory.MonoidalCategory
open AbsoluteHodge.Bridge Betti

theorem unit_of_point {W : Hall} {Y : SchFT W.A} (h : Compatible (single Y))
    (y : Y.pt (W.seat (W.loc W.zero)))
    (b : Piece (SFT.base (Sp W.A)) 0 (line W 0)) : Piece Y 0 (line W 0) := by
  obtain ⟨n,m,A,r⟩ := chooseRail W 2 _ 0 b.1
  let s := W.seat (W.loc W.zero)
  let σ : C((SFT.base (Sp W.A)).pt s,Y.pt s) := ContinuousMap.const _ y
  have inj : Function.Injective (pullH ℚ (Y.toBase.an s) 0) := by
    apply Function.LeftInverse.injective (g := pullH ℚ σ 0)
    intro x
    rw [← pullH_comp_apply,show (Y.toBase.an s).comp σ = ContinuousMap.id _ from
      ContinuousMap.ext (fun _ => Subsingleton.elim _ _),pullH_id]
    rfl
  obtain ⟨l,u,R,g,_,hr,_,_,hg,_⟩ := marked_injection b.1 h r Y.toBase W.zero inj
  exact smaller (Piece.of_rail h hr) ((b.2 n m A r).trans hg.sq)

theorem gm_generator (K : IntermediateField ℚ ℂ) [FiniteDimensional ℚ K] :
    Generator (numberPoint K) 1 := by
  let := Resolution.assembled
  obtain ⟨U,e,_⟩ := SnPair.compactify_affine (Gm K)
  refine ⟨U,?_,?_,?_⟩
  · unfold PureInterior
    rw [e]
    exact gm_dimension K
  · rw [e]
    exact unit_of_point (gm_piece (K := K)).1 ((Gm.ptEquiv _).symm 1) ground
  · rw [e]
    exact gm_piece

theorem degree_one (W : Hall) : Generator W 1 := by
  obtain ⟨f,_⟩ := from_point W
  exact (gm_generator W.E).pull f

#print axioms unit_of_point
#print axioms degree_one
end AbsoluteHodge.Bridge.RankTest.Tate
