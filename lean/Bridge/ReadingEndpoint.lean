module
public import Bridge.ReadingHodgeLimit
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



variable [Nonempty I]

def DeepWeights : Prop :=
  ∀ (H : Hall), Function.Injective H.a →
  ∀ (M : AffineCompactification H.A) (a n : ℕ) [Nonempty (Fin n)]
    (b : Marking H (Fin n) (Cell.single M.U) M.d) (R : HodgeSystem 2 H (Fin n)),
    0 < a → 2*(a:ℤ) = (M.d : ℤ) → IsAffine M.U.X →
    PathConnectedSpace (M.U.pt (H.seat (H.loc H.zero))) →
    b.Lattice → b.DefinesRail R → R.Integral → R.BettiIntegral →
    ∀ A : PencilModel H M a, Decorated A → RelatedCycles A →
    ∀ (v : Before (i := (M.d:ℤ)) A) (z : ℂ), NearSpecial A v z →
      (∀ t, A.SendsAll b (A.origin b v) t) → A.deeper A.Q.H.zero b v R

theorem source_of_deep (h : DeepWeights) : SourceTests := by
  intro H inj L a n hn c S pos hd aff pc lat hr int bet A g rel
  exact ⟨fun t _ => A.filtered_limit t c S hr hd pos,
    h H inj L a n c S pos hd aff pc lat hr int bet A g rel⟩

theorem absolute_of_deep (h : DeepWeights) : JSP001047 :=
  absolute_of_source (source_of_deep h)

#print axioms absolute_of_deep
end AbsoluteHodge.Bridge.Affine.Pencil.PencilModel
