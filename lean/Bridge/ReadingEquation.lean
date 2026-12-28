module
public import Bridge.ReadingSlope
public import Bridge.CuspPowerDetector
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


def equation_ready : Prop :=
  ∀ [CManifold ((A.alongFiber x).X.pt (A.alongFiber x).s)]
    [CManifold ((A.alongFiber x).total.pt (A.alongFiber x).s)]
    [CompactSpace ((A.alongFiber x).X.pt (A.alongFiber x).s)]
    [CompactSpace ((A.alongFiber x).total.pt (A.alongFiber x).s)]
    (L : Fiber.Mask (A.alongFiber x))
    (P : LogPole ((A.alongFiber x).X.pt (A.alongFiber x).s))
    (τ : KForm ((A.alongFiber x).total.pt (A.alongFiber x).s)),
    HasEquation P.r → (∀ t, P.r t = 0 ↔ t ∈ (G₀).bdry) →
    ∀ j : ℤ, ∀ v ∈ ((middleTwist R a).dual.fiber (A.route.lift x)).F j,
      ∃ α : Form ((G₀).X.pt (G₀).s), α.HasDeg M.d ∧
        OpenMatch (readSum M b rfl (A.route.lift x) v) α ∧ L.Prepared P τ α (M.d-1) (j+a)

theorem flags_of_equation_ready (send : A.SendsAll b (A.origin b sp) x)
    (ha : 2*(a:ℤ) = (M.d:ℤ)) (pa : 0 < a) (ready : A.equation_ready x b R) :
    MetricFlags ((middleTwist R a).dual.fiber (A.route.lift x)) (Q₀)
      (A.Q.T.flag (U₀) x) (D₀) := by
  have : Smooth (G₀).X.π := (G₀).M.snc.smooth
  have : Smooth (G₀).total.π := (snc (G₀).M).smooth
  have : IsProjective (G₀).X.π := (G₀).M.projective
  have : IsProjective (G₀).total.π := projective (G₀).M
  have : CompactSpace ((G₀).X.pt (G₀).s) := (G₀).X.π.compactSpace_an (G₀).s
  have : CompactSpace ((G₀).total.pt (G₀).s) := (G₀).total.π.compactSpace_an (G₀).s
  obtain ⟨τ⟩ := projective_kForm (G₀).s (G₀).total.π
  obtain ⟨T⟩ := (G₀).mask_exists
  obtain ⟨P,eqP,zero⟩ := (G₀).pole_equation_exists
  exact A.actual_flags x b sp T P τ send R ha pa (A.rapid_proved x T P zero) (ready T P τ eqP zero)

variable [Nonempty I]
theorem equation_sector (pc : PathConnectedSpace (M.U.pt (W.seat (W.loc W.zero))))
    (hr : b.DefinesRail R) (ha : 2*(a:ℤ) = (M.d:ℤ)) (pa : 0 < a)
    (N : Nearby.Extension (overMark (W := W) M W.zero).special M.d)
    (ready : ∀ t, Function.Injective (A.Q.H.loc t) → A.equation_ready t b R)
    (deep : ∀ (v : Before (i := (M.d:ℤ)) A) (z : ℂ), NearSpecial A v z →
      (∀ t, A.SendsAll b (A.origin b v) t) → A.deeper A.Q.H.zero b v R) :
    Kernel.FrequentlyOnTube rfl A N (fun v _ => Kernel.AtLimit b rfl A (middleTwist R a) v) := by
  obtain ⟨r,pos,small,hd⟩ := covered A N
  apply Kernel.often_of_imaginary
  filter_upwards [along_im.eventually (near_sector pos)] with y hy hx near
  have send := A.sends_everywhere b pc N pos small hd hy
  exact A.actual_limit b _ R _ near send hr ha pa (deep _ _ near send)
    (fun t inj => A.flags_of_equation_ready t b _ R (send t) ha pa (ready t inj))

#print axioms flags_of_equation_ready
#print axioms equation_sector
end AbsoluteHodge.Bridge.Affine.Pencil.PencilModel
