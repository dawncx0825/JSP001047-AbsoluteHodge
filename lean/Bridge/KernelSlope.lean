module
public import Bridge.RelativeGood
import all OAI.NumberTheory.Transcendence.MumfordTate.M.FamSeed
/-! The moving boundary at t is cut out by the divided difference
of the equation and its value at zero, intersected with the fixed markers.
It moves in a relative simple normal crossings divisor around t = 0. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.Affine.Pencil.Kernel
open AlgebraicGeometry CategoryTheory Limits Filter Set
open OAI.NumberTheory.Transcendence IteratedPeriods
open Scheme.Hom LineBundle Scheme.IdealSheafData Scheme.pt IsLocalRing
open MumfordTate.M.Cultivation Polynomial
set_option maxHeartbeats 2000000
variable {R K : Type} [CommRing R] [Field K] (Y : SchFT R)
    (b g h : Y.X.Raw) (u : (family Y).X.Raw)

def slope : (family Y).X.Raw :=
  (projY Y).rawMap g + time Y * ((projY Y).rawMap (h - b - g) + (time Y - 1) * u)

theorem factor : equation Y b g h u = (projY Y).rawMap b + time Y * slope Y b g h u := by
  rw [equation,arc,slope];ring

theorem slope_reg {L : Y.X.Line} (hb : L.Reg b) (hg : L.Reg g) (hh : L.Reg h)
    (hu : ((projY Y).lineMap L).Reg u) :
    ((projY Y).lineMap L).Reg (slope Y b g h u) := by
  have ht : (family Y).X.RegOn Set.univ (time Y) := fun _ _ => regAt_spCoord ..
  have a : ((projY Y).lineMap L).Reg ((time Y - (1 : (family Y).X.Raw))*u) :=
    fun z => (hu z).left_mul' (((family Y).X.regAtSubring z).sub_mem (ht z trivial)
      ((family Y).X.regAtSubring z).one_mem)
  have r := (((hh.sub hb).sub hg).pull (projY Y)).add a
  exact (hg.pull _).add (fun z => (r z).left_mul' (ht z trivial))

theorem vertical_zero (x : (family Y).X.pt K) (v : (family Y).π.Tangent x)
    (hx : ¬ IsUnit (time Y x.support)) : v.dualPt.eval (time Y) = 0 := by
  have ev : x.eval (time Y) = 0 := not_ne_iff.mp (fun hn => hx ((x.eval_ne_zero_iff _).mp hn))
  rw [Tangent.eval_dualPt,ev,time,spCoord_def,Tangent.raw_base]
  rfl

theorem slope_at_zero [IsLocallyNoetherian (family Y).X] {ι : Type}
    {D : ι → Y.X.IdealSheafData} {J : Y.X.IdealSheafData}
    (st : ∀ x, J.stalk x = Ideal.span {g x})
    (sn : Y.π.SNC (fun k => Option.elim k J D))
    {I : (family Y).X.IdealSheafData} (e : ∀ x, I.stalk x = Ideal.span {slope Y b g h u x})
    (z : (family Y).X) (hz : ¬ IsUnit (time Y z)) :
    (family Y).π.SNCAt z (fun k => Option.elim k I (fun i => (D i).comap (projY Y))) := by
  let x := ((family Y).X.ptOs z).map (residue ((family Y).X.Os z))
  have eq : x.support = z := (Scheme.pt.support_map ..).trans (support_ptOs _)
  rw [← eq] at hz ⊢
  have pb : IsPullback (projY Y) (family Y).π Y.π (Sp.map Polynomial.C) :=
    (Y.cart (Sp.map Polynomial.C)).pb
  refine Seed.sncAt_sameJet x ((sn.baseChange pb).sncAt _) ?_
  rintro (_|i)
  · refine .inr ⟨_,_,stalk_section (projY Y) st _,e _,fun v => ?_⟩
    rw [slope,map_add,map_mul,vertical_zero Y x v hz,zero_mul,add_zero]
  · exact .inl rfl

theorem slope_good [IsProper Y.π] [Nontrivial R]
    [IsLocallyNoetherian (family Y).X] {ι : Type} [Finite ι]
    {D : ι → Y.X.IdealSheafData} {J : Y.X.IdealSheafData}
    (st : ∀ x, J.stalk x = Ideal.span {g x})
    (sn : Y.π.SNC (fun k => Option.elim k J D))
    {I : (family Y).X.IdealSheafData} (e : ∀ x, I.stalk x = Ideal.span {slope Y b g h u x}) :
    ∃ p : R[X], p.eval 0 ≠ 0 ∧ ∀ x, IsUnit (Sp.raw p ((family Y).π x)) →
        (family Y).π.SNCAt x (fun k => Option.elim k I (fun i => (D i).comap (projY Y))) := by
  have : IsProper (family Y).π := MorphismProperty.of_isPullback (P := @IsProper)
    (Y.cart (Sp.map Polynomial.C)).pb inferInstance
  let s : Sp R := Classical.arbitrary (PrimeSpectrum R)
  let v := Sp.map (evalRingHom 0) s
  let E := fun k => Option.elim k I (fun i => (D i).comap (projY Y))
  have good (x : (family Y).X) (hx : (family Y).π x = v) : (family Y).π.SNCAt x E := by
    refine slope_at_zero Y b g h u st sn e x ?_
    rw [time,spCoord_def,isUnit_rawMap,hx,show v = Sp.map (evalRingHom 0) s from rfl,← isUnit_rawMap,Sp.rawMap_map,
      coe_evalRingHom,eval_X,map_zero,Pi.zero_apply]
    exact not_isUnit_zero
  obtain ⟨U,mem,hu⟩ := exists_snc_restrict good
  obtain ⟨_,⟨p,rfl⟩,hp,sub⟩ :=
    PrimeSpectrum.isTopologicalBasis_basic_opens.mem_nhds_iff.mp (U.isOpen.mem_nhds mem)
  have hn := (PrimeSpectrum.mem_basicOpen p v).mp hp
  refine ⟨p,fun he => hn ?_,fun x hx => (snc_restrict_iff U).mp hu x (sub ?_)⟩
  · change p.eval 0 ∈ (s : PrimeSpectrum R).asIdeal
    rw [he]
    exact Ideal.zero_mem _
  · rw [Sp.raw_unit_iff] at hx
    exact (PrimeSpectrum.mem_basicOpen ..).mpr hx

#print axioms slope_good
end AbsoluteHodge.Bridge.Affine.Pencil.Kernel
