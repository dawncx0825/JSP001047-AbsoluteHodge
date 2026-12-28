module
public import Bridge.RelativeHoles
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.Affine.Pencil
open AlgebraicGeometry CategoryTheory Limits Filter Set
open OAI.NumberTheory.Transcendence IteratedPeriods
open Scheme.Hom LineBundle Scheme.IdealSheafData
set_option maxHeartbeats 2000000

open PeriodBounds.MarkedSystems Polynomial
variable {W D : Hall} (F : Pass D W) (C : Cage D)

def travel : W.A[X] →+* C.W.A :=
  (eval₂RingHom C.baseHom.ψ C.w).comp (mapRingHom F.ψ)

theorem factor_open (p : W.A[X]) (pt : F.Pointed) (faith : Function.Injective D.a)
    (l : ℂ → D.A) (lc : D.a (l (p.map W.a.toRingHom).leadingCoeff) =
      (p.map W.a.toRingHom).leadingCoeff)
    (roots : ∀ z ∈ (p.map W.a.toRingHom).roots, D.a (l z) = z) :
    p.map F.ψ = Polynomial.C (l (p.map W.a.toRingHom).leadingCoeff) *
      ((p.map W.a.toRingHom).roots.map fun z => X - Polynomial.C (l z)).prod := by
  have e : D.a.toRingHom.comp F.ψ = W.a.toRingHom :=
    RingHom.ext fun x => congrArg (fun t : W.Pt => t x) pt.anchored
  apply Polynomial.map_injective D.a.toRingHom faith
  rw [Polynomial.map_map,e,Polynomial.map_mul,map_C,Polynomial.map_multiset_prod,Multiset.map_map]
  change _ = Polynomial.C (D.a _) * _
  rw [lc]
  refine (IsAlgClosed.splits _).eq_prod_roots.trans ?_
  congr 2
  apply Multiset.map_congr rfl
  intro z hz
  simp only [Function.comp_apply,Polynomial.map_sub,map_X,map_C]
  rw [show D.a.toRingHom (l z) = z from roots z hz]

theorem clear_open (p : W.A[X]) (pt : F.Pointed) (faith : Function.Injective D.a)
    (l : ℂ → D.A) (lc : D.a (l (p.map W.a.toRingHom).leadingCoeff) =
      (p.map W.a.toRingHom).leadingCoeff)
    (unit : IsUnit (l (p.map W.a.toRingHom).leadingCoeff))
    (roots : ∀ z ∈ (p.map W.a.toRingHom).roots, D.a (l z) = z ∧ l z ∈ C.holes) :
    IsUnit (travel F C p) := by
  let E := eval₂RingHom C.baseHom.ψ C.w
  have aux (m : Multiset ℂ) (h : ∀ z ∈ m, l z ∈ C.holes) :
      IsUnit (E (m.map fun z => X - Polynomial.C (l z)).prod) := by
    induction m using Multiset.induction_on with
    | empty => simp
    | @cons z m ih =>
      rw [Multiset.map_cons,Multiset.prod_cons,map_mul]
      refine IsUnit.mul ?_ (ih fun t ht => h t (Multiset.mem_cons_of_mem ht))
      rw [map_sub]
      simp only [E,coe_eval₂RingHom,eval₂_X,eval₂_C]
      exact C.w_clear (l z) (h z (Multiset.mem_cons_self ..))
  change IsUnit (E (p.map F.ψ))
  rw [factor_open F p pt faith l lc (fun z h => (roots z h).1),map_mul]
  exact ((unit.map Polynomial.C).map E).mul (aux _ fun z h => (roots z h).2)

#print axioms factor_open
#print axioms clear_open
end AbsoluteHodge.Bridge.Affine.Pencil
