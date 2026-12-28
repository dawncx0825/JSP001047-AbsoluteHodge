module
public import Bridge.ReadingResolution
public import Bridge.OpenFinal
public import Bridge.OffFiber
public import Bridge.CuspSNCPrepared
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



theorem filtered_limit (hr : b.DefinesRail R) (ha : 2*(a:ℤ) = (M.d:ℤ)) (pa : 0 < a) :
    A.equation_ready x b R := by
  intro _ _ _ _ L P τ hp zero j v hv
  obtain ⟨α,γ,da,ma,dg,fg,vg⟩ := marked_flag_open M (A.route.lift x) b R hr ha v j hv
  obtain ⟨S,hc,dis,supp⟩ := ma.support
  have dg' : γ.HasDeg ((M.d-1:ℕ):ℤ) := by rwa [show ((M.d-1:ℕ):ℤ) = (M.d:ℤ)-1 by omega]
  refine ⟨α,da,ma,L.prepared_of_axes P τ hp zero hc dis supp dg' fg ?_⟩
  exact fun z _ => (G₀).adapted P γ zero vg z

theorem specialization_flags (send : A.SendsAll b (A.origin b sp) x)
    (hr : b.DefinesRail R) (ha : 2*(a:ℤ) = (M.d:ℤ)) (pa : 0 < a) :
    MetricFlags ((middleTwist R a).dual.fiber (A.route.lift x)) (Q₀)
      (A.Q.T.flag (U₀) x) (D₀) :=
  A.flags_of_equation_ready x b sp R send ha pa (A.filtered_limit x b R hr ha pa)

#print axioms filtered_limit
#print axioms specialization_flags
end AbsoluteHodge.Bridge.Affine.Pencil.PencilModel
