module
public import Bridge.OffMoving
public import Bridge.OffTransfer
public import Bridge.OffLinear

/-! An actual point above the vertical ray retains its ambient coordinates
after projection to the coefficient extension. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.Affine.Pencil.PencilModel
open AlgebraicGeometry CategoryTheory Filter Topology Set
open OAI.NumberTheory.Transcendence Analytic IteratedPeriods
open PeriodBounds PeriodBounds.MarkedSystems PeriodBounds.GeometricFamilies
open Scheme.pt Polynomial
set_option maxHeartbeats 2000000
variable {W : Hall} {M : AffineCompactification W.A} {a : ℕ} (A : PencilModel W M a)
    (x : A.Q.H.Mark)
local notation "F₀" => A.alongFiber x
local notation "Y₀" => ambient (M.baseChange A.F.ψ)

theorem seat_base {w : (family (Y₀)).X.pt ℂ} {t : ℂ}
    (hw : (family (Y₀)).π.pt w = A.curvePoint x t) :
    (Y₀).π.pt ((projY (Y₀)).pt w) = Sp.pt (A.seatAlong x).toRingHom := by
  rw [((Y₀).cart (Sp.map Polynomial.C)).pb.pt_comm,hw,curvePoint,Sp.map_pt,Sp.toRingHom_pt]
  exact congrArg Sp.pt (RingHom.ext fun a => eval₂_C _ _)

theorem seat_time {w : (family (Y₀)).X.pt ℂ} {t : ℂ}
    (hw : (family (Y₀)).π.pt w = A.curvePoint x t) :
    w.eval (time (Y₀)) = t := by
  rw [time,Scheme.Hom.eval_spCoord,hw,curvePoint,Sp.toRingHom_pt,coe_eval₂RingHom,eval₂_X]

abbrev ray (t : ℝ) := {y : A.moving x (Complex.I*t) // A.Q.C.Good x (Complex.I*t)}

abbrev rayLift (t : ℝ) (p : A.ray x t) : (family (Y₀)).X.pt ℂ :=
  A.liftMoving x p.val

theorem ray_base (t : ℝ) (p : A.ray x t) :
    (family (Y₀)).π.pt (A.rayLift x t p) = A.curvePoint x (Off.clock A.Q.r t) :=
  A.liftMoving_base x p.property p.val

def raySeat (t : ℝ) (p : A.ray x t) : A.seatSpace x :=
  ⟨(projY (Y₀)).pt (A.rayLift x t p),A.seat_base x (A.ray_base x t p)⟩

theorem ray_back (t : ℝ) (p : A.ray x t) :
    A.seatBack x (A.raySeat x t p) = A.fixedMap x p.property p.val :=
  Subtype.ext (A.liftMoving_back x p.property p.val)

#print axioms seat_time
#print axioms ray_base
#print axioms ray_back
end AbsoluteHodge.Bridge.Affine.Pencil.PencilModel
