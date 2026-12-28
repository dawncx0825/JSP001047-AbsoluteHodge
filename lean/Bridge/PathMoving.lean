module
public import Bridge.SharpCovered
public import Bridge.PathProper
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.Affine.Pencil
open AlgebraicGeometry CategoryTheory Limits Filter Set
open OAI.NumberTheory.Transcendence IteratedPeriods
open Scheme.Hom LineBundle Scheme.IdealSheafData
set_option maxHeartbeats 2000000

open PeriodBounds PeriodBounds.MarkedSystems PeriodBounds.GeometricFamilies
open Disk Disk.Projection MumfordTate.M Betti Curves Cell Matrix
open Topology
section
variable {W : Hall} {M : AffineCompactification W.A} {n a : ℕ}
    {ι : Type} {j : MovingJet M n}
    {D : ι → (ambient M).X.IdealSheafData} {h : (ambient M).X.Raw}
    {u : (family (ambient M)).X.Raw} {P : Sweep W j D h u} (Q : Ramified P a)


open Polynomial in
theorem Ramified.clock_moving (y : Q.H.Mark) (x : Q.C.W.Pt) (b : Q.C.baseHom.pt x = Q.H.loc y) :
    x.toRingHom.comp Q.clockMap = eval₂RingHom ((P.F.comp Q.F).pt (Q.H.loc y)).toRingHom ((x Q.C.w)^Q.r) := by
  have base (t : P.H.A) : Q.k.ψ (P.C.baseHom.ψ t) = Q.C.baseHom.ψ (Q.F.ψ t) :=
    congrArg (fun g => g.ψ t) Q.branch.base
  apply Polynomial.ringHom_ext
  · intro t
    simp only [clockMap,travel,RingHom.comp_apply,coe_mapRingHom,map_C,coe_eval₂RingHom,eval₂_C,base]
    exact congrArg (fun y : Q.H.Pt => y (Q.F.ψ (P.F.ψ t))) b
  · have pow : Q.k.ψ P.C.w = (show Q.C.W.A from Q.C.w) ^ Q.r := Q.branch.power
    simp only [clockMap,travel,RingHom.comp_apply,coe_mapRingHom,Polynomial.map_X,coe_eval₂RingHom,eval₂_X]
    rw [pow,map_pow]
    rfl

end

open Scheme.pt Polynomial Puiseux
variable {W : Hall} {M : AffineCompactification W.A} {a : ℕ} (A : PencilModel W M a)
local notation "S₀" => overMark M W.zero
local notation "Q₀" => A.Q
local notation "C₀" => A.Q.C
local notation "H₀" => A.Q.H

variable (U : Set ((ambient M).X.pt ℂ))
local notation "Y₀" => ambient (M.baseChange A.F.ψ)
local notation "T₀" => A.Q.T

namespace PencilModel

abbrev seatAlong (v : (H₀).Mark) := (A.sweep.F.comp (Q₀).F).pt ((H₀).loc v)

theorem inside_moving (v : (H₀).Mark) {x : (C₀).W.Pt} (hx : (C₀).baseHom.pt x = (H₀).loc v)
    (small : ∀ z : (family (Y₀)).X.pt ℂ,
      (family (Y₀)).π.pt z = Sp.pt (eval₂RingHom (A.seatAlong v).toRingHom ((x (C₀).w)^(Q₀).r)) →
      z.support ∈ A.sweep.I.support →
      (cylinderMap M A.F.ψ).pt ((projY (Y₀)).pt z) ∈ U) :
    portion (Q₀).main (A.through.pt ⁻¹' U) x := by
  intro y
  let z := (Q₀).arrow.hom.pt y.val
  have hz : (Q₀).host.π.pt z = (C₀).W.seat x := ((Q₀).arrow.an _ y).property
  have eq : (family (Y₀)).π.pt ((Q₀).toFamily.hom.pt z) =
      Sp.pt (eval₂RingHom (A.seatAlong v).toRingHom ((x (C₀).w)^(Q₀).r)) := by
    rw [(Q₀).toFamily.pb.pt_comm,hz,← (Q₀).clock_moving v x hx]
    change (Sp.map (Q₀).k.ψ ≫ Sp.map (travel A.sweep.F A.sweep.C)).pt (Sp.pt x.toRingHom) = _
    rw [← Sp.map_comp,Sp.map_pt,Sp.toRingHom_pt]
  have mem : z.support ∈ (Q₀).arrow.hom.ker.support := by
    change z.support ∈ ((Q₀).arrow.hom.ker.support : Set _)
    rw [support_ker]
    apply subset_closure
    rw [show z = (Q₀).arrow.hom.pt y.val from rfl,support_pt]
    exact mem_range_self ..
  rw [(Q₀).ideal,support_comap] at mem
  have hz' : ((Q₀).toFamily.hom.pt z).support ∈ A.sweep.I.support := by
    rw [support_pt]
    exact mem
  exact small _ eq hz'


abbrev alongFiber (x : (H₀).Mark) := overMark M (A.route.lift x)
abbrev penOver (x : (H₀).Mark) (z : ℂ) := (T₀).atZ x z
abbrev pinOver (x : (H₀).Mark) (z : ℂ) := (C₀).W.loc (A.penOver x z)

theorem seatAlong_base (x : (H₀).Mark) :
    (Sp.map A.F.ψ).pt (Sp.pt (A.seatAlong x).toRingHom) = (A.alongFiber x).s := by
  change _ = W.seat (W.loc (A.route.lift x))
  rw [Sp.map_pt,Sp.toRingHom_pt,A.route.loc_lift]
  rfl

theorem fiber_through {x : (H₀).Mark} {z : ℂ} (good : (C₀).Good x z)
    (y : (Q₀).main.pt ((C₀).W.seat (A.pinOver x z))) :
    (ambient M).π.pt (A.through.pt y.val) = (A.alongFiber x).s := by
  have hy : (Q₀).host.π.pt ((Q₀).arrow.hom.pt y.val) = (C₀).W.seat (A.pinOver x z) :=
    ((Q₀).arrow.an _ y).property
  change (ambient M).π.pt (A.back.pt ((Q₀).arrow.hom.pt y.val)) = _
  rw [A.cart.pt_comm,hy,base,pt_comp,Sp.map_pt (Q₀).baseMap]
  change (Sp.map A.F.ψ).pt (Sp.pt
    ((Sp.pt (A.pinOver x z).toRingHom).toRingHom.comp (Q₀).baseMap)) = _
  rw [Sp.toRingHom_pt,Ramified.baseMap,← RingHom.comp_assoc,
    (Q₀).clock_moving x _ ((T₀).base _ _ good),← A.seatAlong_base x]
  exact congrArg (Sp.map A.F.ψ).pt (congrArg Sp.pt (RingHom.ext fun t => eval₂_C _ _))

#print axioms inside_moving
#print axioms fiber_through
end PencilModel
end AbsoluteHodge.Bridge.Affine.Pencil
