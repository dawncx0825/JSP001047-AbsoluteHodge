module
public import Bridge.ReadingVolume
public import Bridge.ReadingOpen
public import Bridge.OpenMarked
public import Bridge.OpenRealize
public import Bridge.ReadingExplicit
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

theorem read_normal (send : A.SendsAll b (A.origin b sp) x) (c : I × Unit → ℂ) :
    ∃ u ∈ Submodule.span ℂ ({c} : Set (I × Unit → ℂ)),
    ∀ {α : Form ((G₀).X.pt (G₀).s)}, OpenMatch (readSum M b rfl (A.route.lift x) u) α →
      ∀ᶠ z in J₀, ∃ h : A.Q.C.Good x z,
        let η := pullGlobal (A.fixedMap x h)
          (fun t => ((A.fixedEmbedding x h).holImmersion.holAt t).smoothAt)
          ((G₀).spread L.θ α)
        d η = 0 ∧
        (restrictSmooth ℂ _).H M.d (readEquiv A.Q.m (A.penOver x z) ((D₀) *ᵥ c)) =
          integralClass M.d η := by
  obtain ⟨q,hq,send⟩ := send
  have hq' : (q:ℂ) ≠ 0 := by exact_mod_cast hq
  refine ⟨(q:ℂ)⁻¹ • c,Submodule.mem_span_singleton.mpr ⟨_,rfl⟩,?_⟩
  intro α m
  filter_upwards [A.read_open x b (fun j => q • A.origin b sp j) send L _ m] with z hz
  obtain ⟨h,dc,eq⟩ := hz
  refine ⟨h,dc,?_⟩
  have E := read_product A.Q.m (A.penOver x z) _ _ (A.origin_entry b sp) c
  refine (congrArg ((restrictSmooth ℂ _).H M.d) E).trans ?_
  refine Eq.trans (congrArg _ (Finset.sum_congr rfl ?_)) eq
  intro j _
  have scale (v : Fin A.Q.rank → ℚ) :
      extendH ℚ ℂ _ M.d (readFiber A.Q.m (A.penOver x z) (q • v)) =
      (q:ℂ) • extendH ℚ ℂ _ M.d (readFiber A.Q.m (A.penOver x z) v) := by
    rw [← read_rat,← read_rat,← map_smul]
    congr 1
    ext t
    simp
  rw [scale,smul_smul]
  change _ = ((q:ℂ)⁻¹ * c (j,()) * (q:ℂ)) • _
  rw [mul_comm _ (q:ℂ),← mul_assoc,mul_inv_cancel₀ hq',one_mul]
  rfl

#print axioms read_normal
end AbsoluteHodge.Bridge.Affine.Pencil.PencilModel
