module
public import Bridge.ReadingFlag
public import Bridge.ReadingFinal
import OAI.NumberTheory.Transcendence.Geo.Kahler.Scheme
import OAI.NumberTheory.Transcendence.Geo.An.Proper
import OAI.NumberTheory.Transcendence.Geo.An.Separated

/-! A single mask gives actual period representatives of every match,
at arbitrary markings and sufficiently high in the half plane. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.Affine.Pencil.PencilModel
open AlgebraicGeometry CategoryTheory Filter Set Topology
open OAI.NumberTheory.Transcendence Betti IteratedPeriods Analytic Geo
open PeriodBounds PeriodBounds.MarkedSystems PeriodBounds.GeometricFamilies
open Disk Disk.Shore Disk.Shore.Compact
set_option maxHeartbeats 2700000
set_option synthInstance.maxSize 4096
attribute [local instance] AnRegular.assembled Poincare.assembled
    IsProjective.isProper CManifold.metrizableSpace_of_lindelof
variable {W : Hall} {M : AffineCompactification W.A} {a : ℕ} (A : PencilModel W M a)
    (x : A.Q.H.Mark) {I : Type} [Fintype I] [DecidableEq I]
    (b : Marking W I (Cell.single M.U) M.d)
open RankTest RankTest.Tate Matrix Module Kahler Form
variable (sp : Before (i := (M.d:ℤ)) A) (L : Fiber.Mask (A.alongFiber x))
local notation "G₀" => A.alongFiber x
local notation "J₀" => comap Complex.im atTop
local notation "D₀" => Matrix.map (specialized M b rfl sp) (algebraMap ℚ ℂ)
local notation "U₀" => middleTwist A.Q.R a
local notation "Q₀" => A.Q.pol.polar.choose
attribute [local instance] DrCmp.assembled moving_manifold moving_compact ArtinKit.assembled

open scoped ComplexOrder
set_option maxHeartbeats 4600000


open Puiseux Disk.Layers.Front
variable (R : HodgeSystem 2 W I)

def deeper : Prop :=
  ∀ j : ℤ, j ≤ -2 → ∀ c ∈ ((middleTwist R a).dual.fiber (A.route.lift x)).W j,
    ∀ ε : ℝ, 0 < ε → ∃ᶠ y : ℝ in atTop, y^(-j-1) *
      (Q₀).lengthSq (A.Q.T.flag (U₀) x (Complex.I*y)) ((D₀) *ᵥ c) < ε

theorem all_weights (send : A.SendsAll b (A.origin b sp) x) (hr : b.DefinesRail R)
    (ha : 2*(a:ℤ) = (M.d:ℤ)) (pa : 0 < a) (low : A.deeper x b sp R) :
    WeakMetricWeights ((middleTwist R a).dual.fiber (A.route.lift x))
      (Q₀) (A.Q.T.flag (U₀) x) (D₀) := by
  intro j hj v hv ε he
  by_cases h : j ≤ -2
  · exact low j h v hv ε he
  obtain rfl : j = -1 := by omega
  have t := along_im.eventually (A.actual_negative x b sp send R hr ha pa v hv ε he)
  rw [show -(-1:ℤ)-1 = 0 by norm_num]
  simp only [zpow_zero,one_mul]
  exact t.frequently

theorem actual_limit (z : ℂ) (near : NearSpecial A sp z)
    (send : ∀ t, A.SendsAll b (A.origin b sp) t) (hr : b.DefinesRail R)
    (ha : 2*(a:ℤ) = (M.d:ℤ)) (pa : 0 < a) (low : A.deeper A.Q.H.zero b sp R)
    (fl : ∀ t, Function.Injective (A.Q.H.loc t) →
      MetricFlags ((middleTwist R a).dual.fiber (A.route.lift t)) (Q₀)
        (A.Q.T.flag (U₀) t) (D₀)) :
    Kernel.AtLimit b rfl A (middleTwist R a) sp := by
  apply pencil_metric_checks b rfl A _ sp near.fixed
  · exact A.all_weights A.Q.H.zero b sp R (send _) hr ha pa low
  · exact fl

#print axioms all_weights
#print axioms actual_limit
end AbsoluteHodge.Bridge.Affine.Pencil.PencilModel
