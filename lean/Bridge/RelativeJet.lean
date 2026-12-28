module
public import Bridge.RelativeMarkers
public import Bridge.SeedGeometricJet
import OAI.NumberTheory.Transcendence.Geo.Proj.Projective

/-! Data for a relative central equation and its first derivative.
The same data pull back to every further coefficient algebra. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.Affine.Pencil
open AlgebraicGeometry CategoryTheory Limits Filter Set
open OAI.NumberTheory.Transcendence IteratedPeriods
open Scheme.Hom LineBundle Scheme.IdealSheafData
set_option maxHeartbeats 2000000

open IsLocalRing
variable {R B : Type} [CommRing R] [CommRing B] {M : AffineCompactification R} {n : ℕ}

structure MovingJet (M : AffineCompactification R) (n : ℕ) where
  two : 2 ≤ n
  L : (ambient M).X.Line
  w : (ambient M).X.Raw
  g : (ambient M).X.Raw
  I : (ambient M).X.IdealSheafData
  ample : L.IsVeryAmple (ambient M).π
  section_w : L.Reg w
  section_g : L.Reg g
  power : ∃ a : (ambient M).X.Raw, w = a ^ n ∧
    ∀ z, IsUnit (a z) ↔ z ∈ range (enter M).hom
  stalk : ∀ x, I.stalk x = Ideal.span {g x}
  transverse : (ambient M).π.SNC (fun i => Option.elim i I (withMarkers M))

theorem transport_markers (φ : R →+* B) (I : (ambient M).X.IdealSheafData)
    (h : (ambient (M.baseChange φ)).π.SNC
      (fun i => (Option.elim i I (withMarkers M)).comap (cylinderMap M φ))) :
    (ambient (M.baseChange φ)).π.SNC
      (fun i => Option.elim i (I.comap (cylinderMap M φ)) (withMarkers (M.baseChange φ))) := by
  have e : (fun i => (Option.elim i I (withMarkers M)).comap (cylinderMap M φ)) =
      (fun i => Option.elim i (I.comap (cylinderMap M φ)) (withMarkers (M.baseChange φ))) := by
    funext i
    cases i with
    | none => rfl
    | some i => exact marked_comap M φ i
  rw [e] at h
  exact h

namespace MovingJet
variable (j : MovingJet M n)

def pull (φ : R →+* B) : MovingJet (M.baseChange φ) n where
  two := j.two
  L := (cylinderMap M φ).lineMap j.L
  w := (cylinderMap M φ).rawMap j.w
  g := (cylinderMap M φ).rawMap j.g
  I := j.I.comap (cylinderMap M φ)
  ample := j.ample.baseChange (cylinder_square M φ)
  section_w := j.section_w.pull _
  section_g := j.section_g.pull _
  power := by
    obtain ⟨a,ha,hu⟩ := j.power
    refine ⟨(cylinderMap M φ).rawMap a,by rw [ha,map_pow],fun z => ?_⟩
    rw [isUnit_rawMap,hu,in_cylinder]
  stalk := stalk_section _ j.stalk
  transverse := transport_markers φ _ (j.transverse.baseChange (cylinder_square M φ))

theorem units (x : (ambient M).X) : IsUnit (j.w x) ↔ x ∈ range (enter M).hom := by
  obtain ⟨a,e,h⟩ := j.power
  rw [e,Pi.pow_apply,isUnit_pow_iff (show n ≠ 0 by have := j.two; omega),h]

theorem complement : IsAffineOpen ((ambient M).X.unitOpen j.g) := by
  have := projective M
  have := IsProjective.isProper (ambient M).π
  have : CompactSpace (ambient M).X := QuasiCompact.compactSpace_of_compactSpace (ambient M).π
  have := quasiSeparatedSpace_of_quasiSeparated (ambient M).π
  exact j.ample.isAmple.isAffineOpen (ambient M).π j.section_g

include j in
theorem hasJet : HasJet M n := by
  refine ⟨j.L,j.w,j.g,j.ample,j.section_w,j.section_g,j.units,?_,j.complement,
    ⟨j.I,j.stalk,j.transverse⟩,fun h hh => ?_⟩
  · obtain ⟨a,e,h⟩ := j.power
    rw [e]
    exact fun z hz => Ideal.pow_mem_pow (mt (h z).mp hz) _
  · exact ⟨equation _ j.w j.g h 0,equation_reg _ _ _ _ _ j.section_w j.section_g hh (reg_zero _),
      equation_zero ..,equation_one ..,fun _ q hq => arc_jet _ _ _ _ _ _ q hq⟩

#print axioms pull
#print axioms hasJet
end MovingJet
end AbsoluteHodge.Bridge.Affine.Pencil
