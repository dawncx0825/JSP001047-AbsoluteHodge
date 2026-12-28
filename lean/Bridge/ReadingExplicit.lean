module
public import Bridge.ReadingStreams
public import Bridge.ReadingMeet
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
set_option quotPrecheck false
local notation "y₀" => A.route.lift x
local notation "q₀" => (W.loc y₀).toRingHom
local notation "Z₀" => (G₀).X.baseChange (Sp.map q₀)
local notation "t₀" => Sp.pt (RingHom.id ℂ)

theorem closed_on_tube (T : Fiber.Tube (G₀)) {Y : Type} [TopologicalSpace Y] [Plots Y]
    {w : Form ((G₀).total.pt (G₀).s)} (h : ∀ y ∈ T.U, (Form.d w).ZeroAt y)
    {f : C(Y,T.U)} (hf : ∀ y, SmoothAt f y) :
    Form.d (Form.pullGlobal ((subVal T.U).comp f) (fun y => (hf y).subtype_val) w) = 0 := by
  let g := (subVal T.U).comp f
  have hg : ∀ y, SmoothAt g y := fun y => (hf y).subtype_val
  have e : Form.d (Form.pullGlobal g hg w) = Form.pullGlobal g hg (Form.d w) := Form.d_pull w
  change Form.d (Form.pullGlobal g hg w) = 0
  rw [e]
  exact Form.ext_of_eqAt fun y _ => pull_global_zero hg (y := y) (h _ (f y).property)

include send in
theorem read_marked [Smooth (boundarySource M y₀).π] (c : I × Unit → ℂ)
    {α : Form ((Z₀).pt t₀)} (m : Matches M b rfl y₀ c α) :
    ∀ᶠ z in J₀, ∃ (f : C(A.moving x z, (G₀).total.pt (G₀).s)) (hf : ∀ t, HolAt f t),
        (∀ t, (f t).val = A.through.pt t.val) ∧
        let η := Form.pullGlobal f (fun t => (hf t).smoothAt)
          ((G₀).spread L.θ (descend M y₀ α))
        Form.d η = 0 ∧
        (restrictSmooth ℂ _).H M.d
          (∑ j, atUnit c j • extendH ℚ ℂ _ M.d (readFiber A.Q.m (A.penOver x z) (v j))) =
          Form.integralClass M.d η := by
  obtain ⟨k,hk,dk,ak,ca,read⟩ := m
  have : IsProjective (boundarySource M y₀).π := (smooth_proj M y₀).2.2.2
  have : CompactSpace ((boundarySource M y₀).pt t₀) :=
    (boundarySource M y₀).π.compactSpace_an t₀
  obtain ⟨T,h,hy,dc,ev⟩ := L.realize (onBoundary_emb M y₀) (onBoundary_image M y₀)
    hk dk ak ca read
  filter_upwards [A.near_meets x T.op T.sub,
    A.tube_columns_along x T _ v send (atUnit c) hy] with z ht eq
  have hf := A.meet_hol x ht
  refine ⟨(subVal T.U).comp (A.meetMap x ht),fun t => (hf t).subtype_val,
    A.meetMap_val x ht,A.closed_on_tube x T dc (fun t => (hf t).smoothAt),?_⟩
  erw [← eq ht]
  exact ev (A.meetMap x ht) (fun t => (hf t).smoothAt)

#print axioms read_marked
end AbsoluteHodge.Bridge.Affine.Pencil.PencilModel
