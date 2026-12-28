module
public import Bridge.RelativeIntegral
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.Affine.Pencil
open AlgebraicGeometry CategoryTheory Limits Filter Set
open OAI.NumberTheory.Transcendence IteratedPeriods
open Scheme.Hom LineBundle Scheme.IdealSheafData
set_option maxHeartbeats 2000000

open PeriodBounds PeriodBounds.MarkedSystems PeriodBounds.GeometricFamilies Puiseux
open Disk.Layers.Front Topology
variable {W H : Hall} {C : Cage W} {D : Cage H} {F : Pass H W} {r : ℕ}

structure Branch (D : Cage H) (C : Cage W) (F : Pass H W) (r : ℕ)
    (g : Hom D.W C.W) : Prop where
  base : C.baseHom.comp g = F.toHom.comp D.baseHom
  power : g.ψ C.w = D.w ^ r

open Polynomial in
theorem root_line (inj : Function.Injective W.a) (one : C.aux = 1) (r : ℕ) :
    ∃ (H : Hall) (F : Pass H W) (D : Cage H) (g : Hom D.W C.W),
      F.Pointed ∧ Function.Injective H.a ∧ D.aux = 1 ∧ D.cusp ∧ D.large ∧
      Branch D C F r g := by
  let p : W.A[X] := ∏ i ∈ C.holes, (Polynomial.X^r - Polynomial.C i)
  have non : p.eval 1 ≠ 0 := by
    apply IsUnit.ne_zero
    change IsUnit (evalRingHom 1 p)
    unfold p
    rw [map_prod,IsUnit.prod_iff]
    intro i hi
    simp only [coe_evalRingHom,eval_sub,Polynomial.eval_pow,eval_X,one_pow,eval_C]
    rw [← one]
    exact C.clear i hi
  obtain ⟨J,f,B,pt,faith,aux,cusp,large,clear⟩ := puncture inj p non
  let a := f.toHom.comp B.baseHom
  have hz : ∀ i ∈ C.holes, IsUnit ((show B.W.A from B.w)^r - a.ψ i) := by
    unfold p at clear
    rw [map_prod,IsUnit.prod_iff] at clear
    intro i hi
    have e := clear i hi
    rw [map_sub,map_pow] at e
    simp only [travel,RingHom.comp_apply,coe_mapRingHom,map_X,map_C,coe_eval₂RingHom,
      eval₂_X,eval₂_C] at e
    exact e
  let g : Hom B.W C.W := {
    ψ := C.ptHom a.ψ (B.w^r) hz
    le := a.le
    comm := fun x => by
      change C.ptHom a.ψ (B.w^r) hz (algebraMap W.E C.B x) = _
      rw [IsScalarTower.algebraMap_apply W.E W.A C.B,C.ptHom_base]
      exact a.comm x }
  refine ⟨J,f,B,g,pt,faith,aux,cusp,large,?_,C.ptHom_w _ _ hz⟩
  exact Hom.ext (RingHom.ext fun x => C.ptHom_base _ _ hz x)

#print axioms root_line
end AbsoluteHodge.Bridge.Affine.Pencil
