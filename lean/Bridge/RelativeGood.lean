module
public import Bridge.RelativeVertical
import OAI.NumberTheory.Transcendence.Geo.Ideal.Vanishing

/-! A principal open in the relative parameter line, avoiding the bad
locus and meeting the section at one. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.Affine.Pencil
open AlgebraicGeometry CategoryTheory Limits Filter Set
open OAI.NumberTheory.Transcendence IteratedPeriods
open Scheme.Hom LineBundle Scheme.IdealSheafData
set_option maxHeartbeats 2000000

open Polynomial
variable {R : Type} [CommRing R] (Y : SchFT R)

theorem time_one (x : (family Y).X) (s : Sp R)
    (e : (family Y).π x = Sp.map (evalRingHom 1) s) :
    ¬ IsUnit ((time Y - 1 : (family Y).X.Raw) x) := by
  change ¬ IsUnit (((family Y).π.spCoord X - (1 : (family Y).X.Raw)) x)
  rw [← map_one (family Y).π.spCoord,← map_sub,spCoord_def,isUnit_rawMap,e,
    ← isUnit_rawMap,Sp.rawMap_map,coe_evalRingHom,eval_sub,eval_X,eval_one,
    sub_self,map_zero,Pi.zero_apply]
  exact not_isUnit_zero

theorem good_parameter [IsProper Y.π] [Nontrivial R]
    [IsLocallyNoetherian (family Y).X] {ι : Type} [Finite ι]
    {D : ι → Y.X.IdealSheafData} {J : Y.X.IdealSheafData} (b g h : Y.X.Raw)
    (u : (family Y).X.Raw) (st : ∀ x, J.stalk x = Ideal.span {h x})
    (sn : Y.π.SNC (fun k => Option.elim k J D))
    {I : (family Y).X.IdealSheafData} (e : ∀ x, I.stalk x = Ideal.span {equation Y b g h u x}) :
    ∃ p : R[X], p.eval 1 ≠ 0 ∧ ∀ x, IsUnit (Sp.raw p ((family Y).π x)) →
        (family Y).π.SNCAt x (fun k => Option.elim k I (fun i => (D i).comap (projY Y))) := by
  have : IsProper (family Y).π := MorphismProperty.of_isPullback (P := @IsProper)
    (Y.cart (Sp.map Polynomial.C)).pb inferInstance
  let s : Sp R := Classical.arbitrary (PrimeSpectrum R)
  let v := Sp.map (evalRingHom 1) s
  let E := fun k => Option.elim k I (fun i => (D i).comap (projY Y))
  have good (x : (family Y).X) (hx : (family Y).π x = v) : (family Y).π.SNCAt x E :=
    good_one Y b g h u st sn e x (time_one Y x s hx)
  obtain ⟨U,mem,hu⟩ := exists_snc_restrict good
  obtain ⟨_,⟨p,rfl⟩,hp,sub⟩ :=
    PrimeSpectrum.isTopologicalBasis_basic_opens.mem_nhds_iff.mp (U.isOpen.mem_nhds mem)
  have hn := (PrimeSpectrum.mem_basicOpen p v).mp hp
  refine ⟨p,fun he => hn ?_,fun x hx => (snc_restrict_iff U).mp hu x (sub ?_)⟩
  · change p.eval 1 ∈ (s : PrimeSpectrum R).asIdeal
    rw [he]
    exact Ideal.zero_mem _
  · rw [Sp.raw_unit_iff] at hx
    exact (PrimeSpectrum.mem_basicOpen ..).mpr hx

#print axioms good_parameter
end AbsoluteHodge.Bridge.Affine.Pencil
