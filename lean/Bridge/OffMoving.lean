module
public import Bridge.LefEmbedding
public import Bridge.OffDecay
public import OAI.NumberTheory.Transcendence.Geo.Point.Residue

/-! Time and the vanishing equation on each actual moving point. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.Affine.Pencil.PencilModel
open AlgebraicGeometry CategoryTheory Filter Topology Set
open OAI.NumberTheory.Transcendence Analytic IteratedPeriods
open PeriodBounds PeriodBounds.MarkedSystems PeriodBounds.GeometricFamilies
open Scheme.pt Polynomial Scheme.IdealSheafData
set_option maxHeartbeats 1700000
variable {W : Hall} {M : AffineCompactification W.A} {a : ℕ} (A : PencilModel W M a)
    (x : A.Q.H.Mark)
local notation "F₀" => A.alongFiber x
local notation "Q₀" => A.Q
local notation "T₀" => A.Q.T
local notation "C₀" => A.Q.C
local notation "Y₀" => ambient (M.baseChange A.F.ψ)

abbrev liftMoving {z : ℂ} (y : A.moving x z) : (family (Y₀)).X.pt ℂ :=
  (Q₀).toFamily.hom.pt ((Q₀).arrow.hom.pt y.val)

abbrev curvePoint (τ : ℂ) := Sp.pt (eval₂RingHom (A.seatAlong x).toRingHom τ)

abbrev arcEquation := equation (Y₀) A.j.w A.j.g A.h A.u

variable {z : ℂ} (h : A.Q.C.Good x z) (y : A.moving x z)

include h in
theorem liftMoving_base :
    (family (Y₀)).π.pt (A.liftMoving x y) = A.curvePoint x (Puiseux.q z ^ (Q₀).r) := by
  let v := A.pinOver x z
  have base : (C₀).baseHom.pt v = (Q₀).H.loc x := (T₀).base _ _ h
  have hz : (Q₀).host.π.pt ((Q₀).arrow.hom.pt y.val) = (C₀).W.seat v :=
    ((Q₀).arrow.an _ y).property
  have eq : v (C₀).w = Puiseux.q z := (T₀).w _ _ h
  rw [liftMoving,(Q₀).toFamily.pb.pt_comm,hz,curvePoint,← eq,
    ← (Q₀).clock_moving x v base]
  change (Sp.map (Q₀).k.ψ ≫ Sp.map (travel A.sweep.F A.sweep.C)).pt (Sp.pt v.toRingHom) = _
  rw [← Sp.map_comp,Sp.map_pt,Sp.toRingHom_pt]

theorem liftMoving_zero : (A.liftMoving x y).eval A.arcEquation = 0 := by
  let w := (Q₀).arrow.hom.pt y.val
  have mem : w.support ∈ (Q₀).arrow.hom.ker.support := by
    change w.support ∈ ((Q₀).arrow.hom.ker.support : Set _)
    rw [Scheme.Hom.support_ker]
    apply subset_closure
    rw [show w = (Q₀).arrow.hom.pt y.val from rfl,support_pt]
    exact mem_range_self ..
  rw [(Q₀).ideal,support_comap] at mem
  have hz : (A.liftMoving x y).support ∈ A.sweep.I.support := by
    rw [liftMoving,support_pt]
    exact mem
  rw [mem_support_iff_stalk_ne_top,A.sweep.stalk,Ne,Ideal.span_singleton_eq_top] at hz
  exact (eval_eq_zero_iff ..).mpr hz

theorem liftMoving_back :
    (cylinderMap M A.F.ψ).pt ((projY (Y₀)).pt (A.liftMoving x y)) =
      (A.fixedMap x h y).val := rfl

theorem continuous_curvePoint : Continuous (A.curvePoint x) := by
  apply Sp.continuous_pt
  intro p
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp only [map_add]; exact hp.add hq
  | monomial n a => simp only [coe_eval₂RingHom,eval₂_monomial]; fun_prop

#print axioms liftMoving_zero
#print axioms liftMoving_base
#print axioms liftMoving_back
#print axioms continuous_curvePoint
end AbsoluteHodge.Bridge.Affine.Pencil.PencilModel
