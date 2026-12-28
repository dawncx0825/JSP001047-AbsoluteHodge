module
public import Bridge.RelativeEndpoints
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.Affine.Pencil
open AlgebraicGeometry CategoryTheory Limits Filter Set
open OAI.NumberTheory.Transcendence IteratedPeriods
open Scheme.Hom LineBundle Scheme.IdealSheafData
set_option maxHeartbeats 2000000

open PeriodBounds PeriodBounds.MarkedSystems PeriodBounds.GeometricFamilies
variable {W : Hall} {M : AffineCompactification W.A} {a : ℕ}

structure PencilModel (W : Hall) (M : AffineCompactification W.A) (a : ℕ) where
  H : Hall
  F : Pass H W
  pt : F.Pointed
  faithful : Function.Injective H.a
  n : ℕ
  j : MovingJet (M.baseChange F.ψ) n
  ι : Type
  walls : ι → (ambient (M.baseChange F.ψ)).X.IdealSheafData
  h : (ambient (M.baseChange F.ψ)).X.Raw
  u : (family (ambient (M.baseChange F.ψ))).X.Raw
  regular : j.L.Reg h
  free : ((projY _).lineMap j.L).Reg u
  sweep : Sweep H j walls h u
  Q : Ramified sweep a
  B : Primitive Q

theorem models (inj : Function.Injective W.a) (M : AffineCompactification W.A)
    (e : 2*(a:ℤ) = (M.d : ℤ)) (n : ℕ) (hn : 2 ≤ n) :
    ∃ A : PencilModel W M a, A.n = n := by
  obtain ⟨H,F,j,pt,faith,⟨P⟩⟩ := moving_pencil inj M n hn
  obtain ⟨Q⟩ := P.unipotent (a := a) e
  obtain ⟨B⟩ := Q.primitive
  exact ⟨⟨H,F,pt,faith,n,j,_,_,_,_,j.section_g,reg_zero _,P,Q,B⟩,rfl⟩

variable (A : PencilModel W M a)

abbrev PencilModel.route : Pass A.Q.H W := A.F.comp (A.sweep.F.comp A.Q.F)

theorem PencilModel.pointed : A.route.Pointed := A.pt.comp (A.sweep.pt.comp A.Q.pt)

theorem PencilModel.support (x : (ambient (M.baseChange A.F.ψ)).X) :
    (A.sweep.I.comap (sectionAt _ 0)).stalk x ≠ ⊤ ↔
      cylinderMap M A.F.ψ x ∉ range (enter M).hom := by
  rw [A.sweep.central,in_cylinder]

#print axioms models
#print axioms PencilModel.pointed
#print axioms PencilModel.support
end AbsoluteHodge.Bridge.Affine.Pencil
