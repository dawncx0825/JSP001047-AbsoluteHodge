module
public import Bridge.ReadingEquation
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

def residual : Prop :=
  (∀ t, Function.Injective (A.Q.H.loc t) → A.equation_ready t b R) ∧
  ∀ (v : Before (i := (M.d:ℤ)) A) (z : ℂ), NearSpecial A v z →
    (∀ t, A.SendsAll b (A.origin b v) t) → A.deeper A.Q.H.zero b v R

def SourceTests : Prop :=
  ∀ (H : Hall), Function.Injective H.a →
  ∀ (M : AffineCompactification H.A) (a n : ℕ) [Nonempty (Fin n)]
    (b : Marking H (Fin n) (Cell.single M.U) M.d) (R : HodgeSystem 2 H (Fin n)),
    0 < a → 2*(a:ℤ) = (M.d : ℤ) → IsAffine M.U.X →
    PathConnectedSpace (M.U.pt (H.seat (H.loc H.zero))) →
    b.Lattice → b.DefinesRail R → R.Integral → R.BettiIntegral →
    ∀ A : PencilModel H M a, Decorated A → RelatedCycles A → A.residual b R

theorem limit_of_source (tests : SourceTests) : Kernel.LimitComparison := by
  intro H inj L a n hn c S pos hd aff pc lat hr int bet A g rel N
  have h : ∀ (i : ℤ) (hi : i = (L.d:ℤ)) (u : Marking H (Fin n) (Cell.single L.U) i),
      u.Lattice → u.DefinesRail S → Kernel.FrequentlyOnTube hi A N
        (fun sp _ => Kernel.AtLimit u hi A (middleTwist S a) sp) := by
    intro i hi u l r
    subst i
    obtain ⟨ready,deep⟩ := tests H inj L a n u S pos hd aff pc l r int bet A g rel
    exact A.equation_sector u S pc r hd pos N ready deep
  exact h _ hd c lat hr

theorem absolute_of_source (tests : SourceTests) : JSP001047 :=
  absolute_of_limit (limit_of_source tests)

#print axioms absolute_of_source
end AbsoluteHodge.Bridge.Affine.Pencil.PencilModel
