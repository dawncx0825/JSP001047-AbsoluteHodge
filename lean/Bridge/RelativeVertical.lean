module
public import Bridge.RelativeJet
import all OAI.NumberTheory.Transcendence.MumfordTate.M.FamSeed

/-! Along the entire section at one, all relative tangent evaluations
agree with the prescribed member. Use the upstream same-jet lemma. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.Affine.Pencil
open AlgebraicGeometry CategoryTheory Limits Filter Set
open OAI.NumberTheory.Transcendence IteratedPeriods
open Scheme.Hom LineBundle Scheme.IdealSheafData
set_option maxHeartbeats 2000000

open Scheme.pt IsLocalRing MumfordTate.M.Cultivation
variable {R K : Type} [CommRing R] [Field K] (Y : SchFT R)
    (b g h : Y.X.Raw) (u : (family Y).X.Raw)

theorem vertical_one (x : (family Y).X.pt K) (v : (family Y).π.Tangent x)
    (hx : ¬ IsUnit ((time Y - 1 : (family Y).X.Raw) x.support)) :
    v.dualPt.eval (time Y) = 1 := by
  let c := Sp.raw (Polynomial.X - 1 : Polynomial R)
  have z : (family Y).π.rawMap c = (time Y - 1 : (family Y).X.Raw) := by
    change (family Y).π.spCoord (Polynomial.X - 1) = _
    rw [map_sub,map_one]
  have ev : x.eval ((family Y).π.rawMap c) = 0 := by
    rw [z]
    exact not_ne_iff.mp (fun hn => hx ((x.eval_ne_zero_iff _).mp hn))
  have e : v.dualPt.eval ((family Y).π.rawMap c) = 0 := by
    rw [Tangent.eval_dualPt,ev,Tangent.raw_base]
    rfl
  rwa [z,map_sub,map_one,sub_eq_zero] at e

theorem vertical_equation (x : (family Y).X.pt K) (v : (family Y).π.Tangent x)
    (hx : ¬ IsUnit ((time Y - 1 : (family Y).X.Raw) x.support)) :
    v.dualPt.eval ((projY Y).rawMap h) = v.dualPt.eval (equation Y b g h u) := by
  simp only [equation,arc,map_add,map_mul,map_pow,map_sub,map_one,vertical_one Y x v hx,
    one_pow,one_mul,sub_self,zero_mul,add_zero]
  abel

theorem good_one [IsLocallyNoetherian (family Y).X] {ι : Type}
    {D : ι → Y.X.IdealSheafData} {J : Y.X.IdealSheafData}
    (st : ∀ x, J.stalk x = Ideal.span {h x})
    (sn : Y.π.SNC (fun k => Option.elim k J D))
    {I : (family Y).X.IdealSheafData} (e : ∀ x, I.stalk x = Ideal.span {equation Y b g h u x})
    (z : (family Y).X) (hz : ¬ IsUnit ((time Y - 1 : (family Y).X.Raw) z)) :
    (family Y).π.SNCAt z (fun k => Option.elim k I (fun i => (D i).comap (projY Y))) := by
  let x := ((family Y).X.ptOs z).map (residue ((family Y).X.Os z))
  have eq : x.support = z := (Scheme.pt.support_map ..).trans (support_ptOs _)
  rw [← eq] at hz ⊢
  have pb : IsPullback (projY Y) (family Y).π Y.π (Sp.map Polynomial.C) :=
    (Y.cart (Sp.map Polynomial.C)).pb
  refine Seed.sncAt_sameJet x ((sn.baseChange pb).sncAt _) ?_
  rintro (_|i)
  · exact .inr ⟨_,_,stalk_section (projY Y) st _,e _,fun v => vertical_equation Y b g h u x v hz⟩
  · exact .inl rfl

#print axioms vertical_equation
#print axioms good_one
end AbsoluteHodge.Bridge.Affine.Pencil
