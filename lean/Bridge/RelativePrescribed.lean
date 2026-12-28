module
public import Bridge.RelativeTracks
public import Bridge.RelativeSections

/-! The same equation has the required zero jet, intersects the chosen
member at one, and realizes the chosen coefficient loops up to a
nonvanishing common scalar on a cofinite part of the final cage. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.Affine.Pencil
open AlgebraicGeometry CategoryTheory Limits Filter Set
open OAI.NumberTheory.Transcendence IteratedPeriods
open Scheme.Hom LineBundle Scheme.IdealSheafData
set_option maxHeartbeats 2000000

open PeriodBounds.MarkedSystems Polynomial Disk Disk.Arc MumfordTate.M Curves
variable {R : Type} [CommRing R] [Algebra ℚ R] {ι : Type} [Fintype ι]
variable {W : Hall} [Algebra ℚ W.A] {M : AffineCompactification W.A} {n a : ℕ}

def unobstructed {H : Hall} (C : Cage H) : Set ℂ :=
  {z | ∀ d ∈ C.holes, z ≠ H.a d}

theorem unobstructed_open {H : Hall} (C : Cage H) (one : C.aux = 1) :
    (unobstructed C)ᶜ.Finite ∧ 1 ∈ unobstructed C := by
  constructor
  · apply ((C.holes.finite_toSet.image H.a).subset)
    intro z hz
    by_contra h
    exact hz (fun d hd e => h ⟨d,hd,e.symm⟩)
  · intro d hd e
    have h := ((C.clear d hd).map H.a).ne_zero
    rw [map_sub,one,map_one,Ne,sub_eq_zero] at h
    exact h e

theorem prescribed_sweep (inj : Function.Injective W.a) (j : MovingJet M n)
    (e : 2*(a:ℤ) = (M.d : ℤ))
    (d : Option ι → (ambient M).X.Raw) (reg : ∀ i, j.L.Reg (d i))
    (A B D : Data ι W.A)
    (zero : linearSection (ambient M) d A = j.w)
    (jet : linearSection (ambient M) d B = j.g)
    {κ : Type} [Finite κ] {walls : κ → (ambient M).X.IdealSheafData}
    {J : (ambient M).X.IdealSheafData}
    (st : ∀ x, J.stalk x = Ideal.span {linearSection (ambient M) d D x})
    (sn : (ambient M).π.SNC (fun k => Option.elim k J walls))
    (s : W.A →ₐ[ℚ] ℂ) (base : ∀ t, s t = W.a t)
    {U : Set (Space ι)} (ho : IsOpen U) (cut : Through (atPoint s D) U)
    {x : U} {m : ℕ} (γ : Fin m → πpath x x) :
    ∃ (u : Option ι → W.A[X])
      (P : Sweep W j walls (linearSection (ambient M) d D) (varying (ambient M) d u))
      (Q : Ramified P a) (_ : Primitive Q)
      (S : Set ℂ) (f : C(S,U)) (c : ℂ[X]),
      (∀ y, P.I.stalk y = Ideal.span {varying (ambient M) d (coeff A B D u) y}) ∧
      (∀ t, Q.H.a (Q.F.ψ (P.F.ψ t)) = s t) ∧
      1 ∈ S ∧ S ⊆ unobstructed Q.C ∧ Sᶜ.Finite ∧ PathConnectedSpace S ∧ Captures f γ ∧
      (∀ z : S, c.eval (z.val^Q.r) ≠ 0) ∧
      ∀ (z : S) i, eval₂ (s : W.A →+* ℂ) (z.val^Q.r) (coeff A B D u i) =
        c.eval (z.val^Q.r) * component (f z).val i := by
  obtain ⟨u,⟨p⟩⟩ := program A B D s γ ho
  have hh : j.L.Reg (linearSection (ambient M) d D) :=
    (ambient M).π.reg_sum_spCoord reg _
  obtain ⟨P⟩ := sweep_at_one inj j hh (varying_reg _ reg u) st sn
  obtain ⟨Q⟩ := P.unipotent e
  obtain ⟨K⟩ := Q.primitive
  obtain ⟨fin,one⟩ := unobstructed_open Q.C Q.one
  obtain ⟨S,f,so,sub,sf,conn,cap,non,val⟩ := p.tracks ho cut Q.r Q.nz _ fin one
  refine ⟨u,P,Q,K,S,f,p.factor,fun y => ?_,fun t => ?_,so,sub,sf,conn,cap,non,val⟩
  · rw [P.stalk,← varying_coeff,zero,jet]
  · exact (congrArg (fun z : W.Pt => z t) (P.pt.comp Q.pt).anchored).trans (base t).symm

#print axioms unobstructed_open
#print axioms prescribed_sweep
end AbsoluteHodge.Bridge.Affine.Pencil
