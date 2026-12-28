module
public import Bridge.ReadingCoordinates
public import Bridge.ReadingLength
import ComparisonBridge.Full
import OAI.NumberTheory.Transcendence.Geo.An.Eval
import OAI.NumberTheory.Transcendence.Geo.An.Proper
import OAI.NumberTheory.Transcendence.Geo.An.Separated
public import Bridge.PathOrigin
public import Bridge.DyadicFinal
/-! The complex coefficient map and the actual specialization matrix. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.Affine.Pencil
open AlgebraicGeometry CategoryTheory Filter Set Topology Matrix Module
open OAI.NumberTheory.Transcendence Betti IteratedPeriods Analytic Geo Cell
open PeriodBounds PeriodBounds.MarkedSystems PeriodBounds.GeometricFamilies
open Disk Disk.Shore Disk.Shore.Compact Groups
set_option maxHeartbeats 2200000
set_option synthInstance.maxSize 4096
attribute [local instance] AnRegular.assembled Poincare.assembled
section
variable {W : Hall} {Y : SchFT W.A} {i : ℤ} {J : Type} [Fintype J] [DecidableEq J]
    (m : Marking W J (single Y) i) (x : W.Mark)

open Reading MumfordTate
attribute [local instance] ArtinKit.assembled
theorem read_star (u : J × Unit → ℂ) :
    readComplex m x (star u) = conjH _ _ (readComplex m x u) := by
  simp only [readComplex,LinearMap.comp_apply,LinearEquiv.coe_coe,betti,
    Fintype.linearCombination_apply,map_sum,map_smul,singleB_castB,map_smulₛₗ,conjH_extendH_rat]
  rfl

theorem read_bijective : Function.Bijective (readComplex m x) := by
  let := Geo.Comparison.assembled
  let : Cell.Frames.PeriodBC := ⟨fun X s i => X.isBC_period s i⟩
  let := Cell.Frames.Existence.assemblyStep
  let q := (W.loc x).toRingHom
  let h := afterPt q
  let c := Y.cart (Sp.map q)
  let hc := Along.isCart_singleCart c
  let f := Frames.ofB (s := RingHom.id ℂ) ((m.b x).map (hc.pullBEquiv ℚ i h))
  have eq (j : J) : (Along.singleCart c).pullB ℚ i h (m.b x j) = f.b j :=
    ((m.b x).map_apply (hc.pullBEquiv ℚ i h) j).symm
  have bij : Function.Bijective (betti (m.b x)) := by
    have z : betti (m.b x) = (hc.pullBEquiv ℂ i h).symm.toLinearMap.comp f.B := by
      apply LinearMap.ext
      intro v
      apply (hc.pullBEquiv ℂ i h).injective
      change _ = (hc.pullBEquiv ℂ i h) ((hc.pullBEquiv ℂ i h).symm (f.B v))
      rw [LinearEquiv.apply_symm_apply]
      exact betti_along h eq v
    rw [z]
    exact (hc.pullBEquiv ℂ i h).symm.bijective.comp f.bijective_B
  have hu : Function.Bijective (atUnit (I := J)) := by
    refine ⟨fun u v e => ?_, fun w => ⟨fun j => w j.1,rfl⟩⟩
    ext ⟨j,⟨⟩⟩
    exact congrFun e j
  exact (singleB _ ℂ i Y).bijective.comp (bij.comp hu)

def readEquiv := LinearEquiv.ofBijective (readComplex m x) (read_bijective m x)

#print axioms read_star
#print axioms read_bijective
end
end AbsoluteHodge.Bridge.Affine.Pencil
