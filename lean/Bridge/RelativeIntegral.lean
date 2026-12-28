module
public import Bridge.RelativeSweep
public import Bridge.RationalMeasurement
public import Bridge.OrbitRealPowerDisk
import OAI.NumberTheory.Transcendence.PeriodBounds.GeometricFamilies.VariationProofs
import OAI.NumberTheory.Transcendence.PeriodBounds.GeometricFamilies.FunctorialityProofs
import OAI.NumberTheory.Transcendence.PeriodBounds.GeometricFamilies.GeneratorsProofs
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.Affine.Pencil
open AlgebraicGeometry CategoryTheory Limits Filter Set
open OAI.NumberTheory.Transcendence IteratedPeriods
open Scheme.Hom LineBundle Scheme.IdealSheafData
set_option maxHeartbeats 2000000

open PeriodBounds PeriodBounds.MarkedSystems PeriodBounds.GeometricFamilies
variable {W : Hall} {M : AffineCompactification W.A} {n : ℕ}
    {ι : Type} {j : MovingJet M n}
    {D : ι → (ambient M).X.IdealSheafData} {h : (ambient M).X.Raw}
    {u : (family (ambient M)).X.Raw} (P : Sweep W j D h u)

abbrev Sweep.fibers := moving P.I P.F P.C

theorem Sweep.integral {a : ℕ} (e : 2*(a:ℤ) = (M.d : ℤ)) :
    ∃ (k : ℕ) (m : Marking P.C.W (Fin k) (Cell.single P.fibers) M.d)
      (R : HodgeSystem 2 P.C.W (Fin k)),
      m.Lattice ∧ m.DefinesRail R ∧
      (R.tensor (HodgeSystem.tate 2 P.C.W a)).IntegralVariation 0 := by
  let := BettiMarkingLaws.holds
  let := MarkedGeneratorLaws.holds
  let := Disk.projective_glow
  let := GriffithsVariation.holds
  exact Disk.marked_twist 2 (H := P.C.W) (Y := P.fibers) P.transverse.smooth P.proj e.symm

#print axioms Sweep.integral
end AbsoluteHodge.Bridge.Affine.Pencil
