module
public import Bridge.RelativeCycles
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.Affine.Pencil
open AlgebraicGeometry CategoryTheory Limits Filter Set
open OAI.NumberTheory.Transcendence IteratedPeriods
open Scheme.Hom LineBundle Scheme.IdealSheafData
set_option maxHeartbeats 2000000

open PeriodBounds PeriodBounds.MarkedSystems PeriodBounds.GeometricFamilies Puiseux Cell
open Disk.Layers.Front
variable {W : Hall} {M : AffineCompactification W.A} {n a : ℕ}
    {ι : Type} {j : MovingJet M n}
    {D : ι → (ambient M).X.IdealSheafData} {h : (ambient M).X.Raw}
    {u : (family (ambient M)).X.Raw} {P : Sweep W j D h u} (Q : Ramified P a)
open Polynomial

theorem Ramified.gate_time :
    Q.C.gate.ψ.comp (Q.k.ψ.comp (travel P.F P.C)) =
      (Q.F.ψ.comp P.F.ψ).comp (evalRingHom 1) := by
  have gate : Q.C.gate.ψ.comp Q.C.baseHom.ψ = RingHom.id Q.H.A := by
    rw [Q.C.gate_toHom]
    exact congrArg Hom.ψ Q.C.retract
  have w : Q.C.gate.ψ Q.C.w = 1 := by
    rw [Q.C.gate_toHom,Q.C.originHom_w,Q.one]
  have base (t : P.H.A) : Q.k.ψ (P.C.baseHom.ψ t) = Q.C.baseHom.ψ (Q.F.ψ t) :=
    congrArg (fun g => g.ψ t) Q.branch.base
  apply Polynomial.ringHom_ext
  · intro x
    simp only [travel,RingHom.comp_apply,coe_mapRingHom,map_C,coe_eval₂RingHom,eval₂_C,
      coe_evalRingHom,eval_C,base]
    exact DFunLike.congr_fun gate _
  · have power : Q.k.ψ P.C.w = (show Q.C.W.A from Q.C.w) ^ Q.r := Q.branch.power
    simp only [travel,RingHom.comp_apply,coe_mapRingHom,Polynomial.map_X,coe_eval₂RingHom,eval₂_X,
      coe_evalRingHom,eval_X,map_one]
    rw [power,map_pow,w,one_pow]

variable (P) in
theorem Sweep.central (x : (ambient M).X) :
    (P.I.comap (sectionAt (ambient M) 0)).stalk x ≠ ⊤ ↔ x ∉ range (enter M).hom := by
  rw [stalk_section _ P.stalk,equation_zero,Ne,Ideal.span_singleton_eq_top,j.units]

variable (P) in
theorem Sweep.endpoint (x : (ambient M).X) :
    (P.I.comap (sectionAt (ambient M) 1)).stalk x = Ideal.span {h x} := by
  rw [stalk_section _ P.stalk,equation_one]

#print axioms Ramified.gate_time
#print axioms Sweep.central
#print axioms Sweep.endpoint
end AbsoluteHodge.Bridge.Affine.Pencil
