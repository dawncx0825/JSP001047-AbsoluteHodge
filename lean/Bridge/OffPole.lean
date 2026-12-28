module
public import Bridge.OffProper
public import Bridge.OffNet
public import Bridge.ReadingFlag

/-! Uniform rapid approach to the pole outside the chosen mask, along the
actual geometric pencil at an arbitrary marking. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.Affine.Pencil.PencilModel
open AlgebraicGeometry CategoryTheory Filter Topology Set
open OAI.NumberTheory.Transcendence Analytic IteratedPeriods
open PeriodBounds PeriodBounds.MarkedSystems PeriodBounds.GeometricFamilies
open Disk.Shore
set_option maxHeartbeats 2400000
set_option synthInstance.maxSize 4096
variable {W : Hall} {M : AffineCompactification W.A} {a : ℕ} (A : PencilModel W M a)
    (x : A.Q.H.Mark)
local notation "F₀" => A.alongFiber x
local notation "Y₀" => ambient (M.baseChange A.F.ψ)

variable [CManifold ((A.alongFiber x).X.pt (A.alongFiber x).s)]
    [CManifold ((A.alongFiber x).total.pt (A.alongFiber x).s)]
    (L : Fiber.Mask (A.alongFiber x))
    (P : LogPole ((A.alongFiber x).X.pt (A.alongFiber x).s))

theorem rapid_proved (hp : ∀ x', P.r x' = 0 ↔ x' ∈ (F₀).bdry) :
    A.rapid x L P := by
  intro k
  have pr := projective (M.baseChange A.F.ψ)
  have : IsProjective (family (Y₀)).π :=
    IsProjective.of_isPullback ((Y₀).cart (Sp.map Polynomial.C)).pb pr
  have := IsProjective.isProper (family (Y₀)).π
  let D (t : ℝ) (p : A.ray x t) := A.seatBack x (A.raySeat x t p)
  let test (t : ℝ) (p : A.ray x t) := D t p ∉ L.U →
    P.r ((F₀).down.an (F₀).s (D t p)) ≤ t ^ k
  have hq := ((A.continuous_curvePoint x).tendsto 0).comp (Off.clock_zero A.Q.nz)
  have h := Off.eventually_proper hq (family (Y₀)).π.isProperMap_pt
    (A.rayLift x) (A.ray_base x) test (A.ray_net x L P hp k)
  filter_upwards [h] with t ht good y
  have hy := ht ⟨y,good⟩
  unfold test D at hy
  rw [A.ray_back] at hy
  exact hy

#print axioms rapid_proved
end AbsoluteHodge.Bridge.Affine.Pencil.PencilModel
