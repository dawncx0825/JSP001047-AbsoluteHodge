module
public import Bridge.RelativeFactor
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.Affine.Pencil
open AlgebraicGeometry CategoryTheory Limits Filter Set
open OAI.NumberTheory.Transcendence IteratedPeriods
open Scheme.Hom LineBundle Scheme.IdealSheafData
set_option maxHeartbeats 2000000

open PeriodBounds.MarkedSystems Polynomial
variable {W D : Hall} (F : Pass D W) (C : Cage D)

theorem at_one (h : C.aux = 1) :
    C.gate.ψ.comp (travel F C) = F.ψ.comp (evalRingHom 1) := by
  have e : C.gate.ψ.comp C.baseHom.ψ = RingHom.id D.A := by
    rw [C.gate_toHom]
    exact congrArg Hom.ψ C.retract
  have w : C.gate.ψ C.w = 1 := by
    rw [C.gate_toHom,C.originHom_w,h]
  apply Polynomial.ringHom_ext
  · intro a
    simp only [travel,RingHom.comp_apply,coe_mapRingHom,map_C,coe_eval₂RingHom,eval₂_C,
      coe_evalRingHom,eval_C]
    exact DFunLike.congr_fun e _
  · simp only [travel,RingHom.comp_apply,coe_mapRingHom,map_X,coe_eval₂RingHom,eval₂_X,
      coe_evalRingHom,eval_X,map_one,w]

theorem puncture (inj : Function.Injective W.a) (p : W.A[X]) (hp : p.eval 1 ≠ 0) :
    ∃ (D : Hall) (f : Pass D W) (C : Cage D), f.Pointed ∧ Function.Injective D.a ∧
      C.aux = 1 ∧ C.cusp ∧ C.large ∧ IsUnit (travel f C p) := by
  classical
  let q := p.map W.a.toRingHom
  have v : q.eval 1 ≠ 0 := by
    have eq := eval_map_apply (p := p) W.a.toRingHom 1
    rw [map_one] at eq
    exact eq.symm ▸ (map_ne_zero_iff W.a inj).mpr hp
  have nq : q ≠ 0 := fun e => v (by rw [e,eval_zero])
  let s := insert 0 (insert (-1) q.roots.toFinset)
  have hn : 1 ∉ s := by
    simp only [s,Finset.mem_insert,Multiset.mem_toFinset,mem_roots nq,IsRoot]
    norm_num [v]
  obtain ⟨H,f,B,l,pt,faith,aux,cusp,large,roots,lc,unit⟩ := realize_holes W s
    (by simp [s]) (by simp [s]) hn q.leadingCoeff (leadingCoeff_ne_zero.mpr nq)
  exact ⟨H,f,B,pt,faith,aux,cusp,large,clear_open f B p pt faith l lc unit
    (fun z hz => roots z (by simp [s,show z ∈ q.roots from hz]))⟩

#print axioms puncture
#print axioms at_one
end AbsoluteHodge.Bridge.Affine.Pencil
