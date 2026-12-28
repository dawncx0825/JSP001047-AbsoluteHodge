module
public import Bridge.ReadingWeight
public import Bridge.CuspLogSupport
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


theorem along_im : Tendsto (fun y : ℝ => Complex.I*y) atTop (comap Complex.im atTop) := by
  have hI : Complex.im ∘ (fun y : ℝ => Complex.I*y) = id := by
    funext y
    simp
  rw [tendsto_comap_iff,hI]
  exact tendsto_id

theorem along_rate (b : ℤ) (B : ℝ) {δ : ℝ} (pδ : 0 < δ) :
    ∃ k : ℤ, ∀ᶠ y : ℝ in atTop, 0 < y^k ∧ y^k ≤ δ ∧ B * y^k ≤ 2 * y^b := by
  let k := min (b-1) (-1)
  refine ⟨k,?_⟩
  filter_upwards [eventually_ge_atTop 1,eventually_ge_atTop B,eventually_ge_atTop δ⁻¹] with y hy hb hd
  have py : 0 < y := by linarith
  have pu : 0 < y^k := zpow_pos py _
  refine ⟨pu,(zpow_le_zpow_right₀ hy (min_le_right _ _)).trans ?_,?_⟩
  · rw [_root_.zpow_neg_one]
    exact (inv_le_comm₀ py pδ).mpr hd
  calc
    _ ≤ y * y^k := mul_le_mul_of_nonneg_right hb pu.le
    _ = y^((1:ℤ)+k) := by rw [zpow_add₀ py.ne',zpow_one]
    _ ≤ y^b := zpow_le_zpow_right₀ hy (by unfold k; omega)
    _ ≤ _ := by linarith [zpow_pos py b]

#print axioms along_rate
end AbsoluteHodge.Bridge.Affine.Pencil.PencilModel
