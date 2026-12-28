module
public import Bridge.RelativeMoving
public import Bridge.RelativeBertiniHall
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.Affine.Pencil
open AlgebraicGeometry CategoryTheory Limits Filter Set
open OAI.NumberTheory.Transcendence IteratedPeriods
open Scheme.Hom LineBundle Scheme.IdealSheafData
set_option maxHeartbeats 2000000

open PeriodBounds.MarkedSystems Polynomial
variable {W : Hall} {M : AffineCompactification W.A} {n : ℕ}
    {ι : Type} [Finite ι]

/-- A single global section over the polynomial line, together with an
actual punctured line over which its zero scheme is smooth projective. -/
structure Sweep (W : Hall) {M : AffineCompactification W.A} {n : ℕ} (j : MovingJet M n)
    (D : ι → (ambient M).X.IdealSheafData) (h : (ambient M).X.Raw)
    (u : (family (ambient M)).X.Raw) where
  I : (family (ambient M)).X.IdealSheafData
  stalk : ∀ x, I.stalk x = Ideal.span {equation (ambient M) j.w j.g h u x}
  H : Hall
  F : Pass H W
  pt : F.Pointed
  faithful : Function.Injective H.a
  C : Cage H
  one : C.aux = 1
  cusp : C.cusp
  large : C.large
  T : C.TangentialMarking
  proj : IsProjective (moving I F C).π
  transverse : (moving I F C).π.SNC (cuts I D F C)
  dim : ∀ z, (moving I F C).π.rdim z = M.d

theorem sweep_at_one (inj : Function.Injective W.a) (j : MovingJet M n)
    {D : ι → (ambient M).X.IdealSheafData} {h : (ambient M).X.Raw}
    {J : (ambient M).X.IdealSheafData} {u : (family (ambient M)).X.Raw}
    (hh : j.L.Reg h) (hu : ((projY (ambient M)).lineMap j.L).Reg u)
    (st : ∀ x, J.stalk x = Ideal.span {h x})
    (sn : (ambient M).π.SNC (fun k => Option.elim k J D)) :
    Nonempty (Sweep W j D h u) := by
  have := projective M
  have := IsProjective.isProper (ambient M).π
  have := (snc M).smooth
  have := Algebra.FiniteType.isNoetherianRing W.E W.A
  have := LocallyOfFiniteType.isLocallyNoetherian (family (ambient M)).π
  obtain ⟨I,e⟩ := exists_ideal_line (equation_reg _ _ _ _ _ j.section_w j.section_g hh hu)
  obtain ⟨p,hp,ok⟩ := good_parameter (ambient M) _ _ _ _ st sn e
  obtain ⟨H,F,C,pt,faith,one,cusp,large,clear⟩ := puncture inj p hp
  obtain ⟨pr,t,d⟩ := moving_properties I D F C (dimension M) p clear ok
  exact ⟨⟨I,e,H,F,pt,faith,C,one,cusp,large,(C.exists_shaft cusp).some,pr,t,d⟩⟩

theorem moving_pencil (inj : Function.Injective W.a) (M : AffineCompactification W.A)
    (n : ℕ) (hn : 2 ≤ n) :
    ∃ (H : Hall) (F : Pass H W) (j : MovingJet (M.baseChange F.ψ) n),
      F.Pointed ∧ Function.Injective H.a ∧
      Nonempty (Sweep H j (withMarkers (M.baseChange F.ψ)) j.g 0) := by
  obtain ⟨H,F,pt,faith,⟨j⟩⟩ := moving_jet inj M n hn
  exact ⟨H,F,j,pt,faith,sweep_at_one faith j j.section_g (reg_zero _) j.stalk j.transverse⟩

#print axioms sweep_at_one
#print axioms moving_pencil
end AbsoluteHodge.Bridge.Affine.Pencil
