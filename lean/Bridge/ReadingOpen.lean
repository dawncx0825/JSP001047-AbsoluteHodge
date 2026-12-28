module
public import Bridge.ReadingFamily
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
    (v : I → Fin A.Q.rank → ℚ)
    (send : ∀ j, A.Sends x (coordinates M b rfl (A.route.lift x) (Pi.single j 1)) (v j))
    (L : Fiber.Mask (A.alongFiber x))
local notation "G₀" => A.alongFiber x
local notation "J₀" => comap Complex.im atTop

include send in
theorem read_open (c : I × Unit → ℂ)
    {α : Form ((G₀).X.pt (G₀).s)} (m : OpenMatch (readSum M b rfl (A.route.lift x) c) α) :
    ∀ᶠ z in J₀, ∃ h : A.Q.C.Good x z,
        let η := Form.pullGlobal (A.fixedMap x h)
          (fun t => ((A.fixedEmbedding x h).holImmersion.holAt t).smoothAt)
          ((G₀).spread L.θ α)
        Form.d η = 0 ∧
        (restrictSmooth ℂ _).H M.d
          (∑ j, atUnit c j • extendH ℚ ℂ _ M.d (readFiber A.Q.m (A.penOver x z) (v j))) =
          Form.integralClass M.d η := by
  obtain ⟨T,h,hy,dc,ev⟩ := L.realizeOpen m
  filter_upwards [A.near_meets x T.op T.sub,
    A.tube_columns_along x T _ v send (atUnit c) hy] with z ht eq
  have hf := A.meet_hol x ht
  refine ⟨ht.good,A.closed_on_tube x T dc (fun t => (hf t).smoothAt),?_⟩
  erw [← eq ht]
  exact ev (A.meetMap x ht) (fun t => (hf t).smoothAt)

#print axioms read_open
end AbsoluteHodge.Bridge.Affine.Pencil.PencilModel
