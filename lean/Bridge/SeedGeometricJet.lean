module
public import Bridge.SeedParameterRel
public import Bridge.SeedMarkedDual

/-! Geometric interpolation on each field fiber, and the relation
between the central support and the actual columns before specialization. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.Affine
open AlgebraicGeometry CategoryTheory Limits Filter
open OAI.NumberTheory.Transcendence Spread Spread.Tower IteratedPeriods
set_option maxHeartbeats 2200000
namespace Pencil
open ProjectiveLine SFT Set Disk.Layers
open Scheme.Hom IsLocalRing LineBundle

open Betti PeriodBounds.MarkedSystems PeriodBounds.GeometricFamilies
variable {R : Type} [CommRing R] (M : AffineCompactification R)

def HasJet (n : ℕ) : Prop :=
  ∃ (L : (ambient M).X.Line) (b g : (ambient M).X.Raw),
    L.IsVeryAmple (ambient M).π ∧ L.Reg b ∧ L.Reg g ∧
    (∀ z, IsUnit (b z) ↔ z ∈ range (enter M).hom) ∧
    (∀ z, z ∉ range (enter M).hom → b z ∈ maximalIdeal ((ambient M).X.Os z) ^ n) ∧
    IsAffineOpen ((ambient M).X.unitOpen g) ∧
    (∃ I : (ambient M).X.IdealSheafData, (∀ z, I.stalk z = Ideal.span {g z}) ∧
        (ambient M).π.SNC (fun j => Option.elim j I (withMarkers M))) ∧
    ∀ h, L.Reg h → ∃ w, ((projY (ambient M)).lineMap L).Reg w ∧
      (sectionAt (ambient M) 0).rawMap w = b ∧ (sectionAt (ambient M) 1).rawMap w = h ∧
      ∀ (S : Scheme.{0}) (q : S ⟶ (family (ambient M)).X),
        q.rawMap (time (ambient M)) ^ 2 = 0 →
        q.rawMap w = (q ≫ projY (ambient M)).rawMap b +
          q.rawMap (time (ambient M)) * (q ≫ projY (ambient M)).rawMap g

theorem field_jet {K : Type} [Field K] [CharZero K]
    (P : AffineCompactification K) (n : ℕ) (hn : 2 ≤ n) : HasJet P n := by
  obtain ⟨L,b,ha,hb,hU,pow⟩ := central_section P n hn
  obtain ⟨g,hg,af,snc⟩ := transverse P ha
  refine ⟨L,b,g,ha,hb,hg,hU,pow,af,snc,fun h hh => ?_⟩
  exact ⟨equation _ b g h 0,equation_reg _ _ _ _ _ hb hg hh (reg_zero _),
    equation_zero ..,equation_one ..,fun _ q hq => arc_jet _ _ _ _ _ _ q hq⟩

theorem geometric_jet {K : Type} [Field K] [CharZero K]
    (s : R →+* K) (n : ℕ) (hn : 2 ≤ n) : HasJet (M.baseChange s) n :=
  field_jet _ n hn

theorem zero_support (F : Fiber R) {b : (ambient F.M).X.Raw}
    (hb : ∀ z, IsUnit (b z) ↔ z ∈ range (enter F.M).hom)
    (g h : (ambient F.M).X.Raw) (u : (family (ambient F.M)).X.Raw) :
    F.special = {x | ¬ IsUnit ((sectionAt (ambient F.M) 0).rawMap
      (equation (ambient F.M) b g h u) x.val.support)} := by
  rw [equation_zero,F.special_eq]
  exact Set.ext fun x => not_congr (hb x.val.support).symm

#print axioms field_jet
#print axioms geometric_jet
#print axioms zero_support
end Pencil
end AbsoluteHodge.Bridge.Affine
