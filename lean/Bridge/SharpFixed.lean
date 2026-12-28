module
public import Bridge.SharpCovered
import OAI.NumberTheory.Transcendence.PeriodBounds.GeometricFamilies.FunctorialityProofs
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.Affine.Pencil
open AlgebraicGeometry CategoryTheory Limits Filter Set
open OAI.NumberTheory.Transcendence IteratedPeriods
open Scheme.Hom LineBundle Scheme.IdealSheafData
set_option maxHeartbeats 2000000

open PeriodBounds PeriodBounds.MarkedSystems PeriodBounds.GeometricFamilies
open Disk MumfordTate.M Betti Curves Cell Matrix
open Topology
open Scheme.pt Polynomial Puiseux
variable {W : Hall} {M : AffineCompactification W.A} {a : ℕ} (A : PencilModel W M a)
local notation "S₀" => overMark M W.zero
local notation "Q₀" => A.Q
local notation "C₀" => A.Q.C
local notation "H₀" => A.Q.H

variable (N : Disk.Nearby.Extension (overMark (W := W) M W.zero).special M.d)
local notation "Y₀" => ambient (M.baseChange A.F.ψ)
local notation "T₀" => A.Q.T
local notation "U₀" => Fin A.Q.rank × Unit
local notation "V₀" => A.Q.R.tensor (HodgeSystem.tate 2 A.Q.C.W a)
open Disk.Layers.Front

variable {x : A.Q.C.W.Mark} (hx : portion A.Q.main (tubeDomain A N) (A.Q.C.W.loc x))

def specializeAt : Before (i := (M.d : ℤ)) A :=
  (unitCopy _).toLinearMap ∘ₗ (readFiber (Q₀).m x).symm.toLinearMap ∘ₗ
    pullH ℚ (toPortion hx) M.d ∘ₗ pullH ℚ (inTube A N) M.d ∘ₗ N.map

theorem specialize_fixed {r : ℝ} (pos : 0 < r) (small : r ≤ (C₀).r ((H₀).loc (H₀).zero))
    (hd : ∀ z ∈ sector r, portion (Q₀).main (tubeDomain A N) ((C₀).W.loc ((T₀).atZ (H₀).zero z)))
    {z : ℂ} (hz : z ∈ sector r) (v : cohom ℚ (S₀).special M.d) :
    ((T₀).mon (V₀).toArithmeticSystem).val *ᵥ specializeAt A N (x := (T₀).atZ (H₀).zero z) (hd z hz) v =
      specializeAt A N (x := (T₀).atZ (H₀).zero z) (hd z hz) v := by
  let := BettiMarkingLaws.holds
  have h := BettiMarkingLaws.solid (Q₀).admissible.2
  have eq := sector_fixed (T₀) (Q₀).m h (Q₀).rail.toDefinesArithmeticTransport pos small hd hz
    (pullH ℚ (inTube A N) M.d (N.map v))
  have twist := unit_mon (T₀) (Q₀).R a 1
  simp only [pow_one] at twist
  simp only [specializeAt,LinearMap.comp_apply,LinearEquiv.coe_coe]
  rw [← twist]
  exact congrArg (unitCopy _) eq

#print axioms specialize_fixed
end AbsoluteHodge.Bridge.Affine.Pencil
