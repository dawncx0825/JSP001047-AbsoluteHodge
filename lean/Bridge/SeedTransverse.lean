module
public import Bridge.SeedCylinderSNC
public import OAI.NumberTheory.Transcendence.Geo.Proj.VeryAmple
public import OAI.NumberTheory.Transcendence.Geo.Proj.AmpleProper
public import OAI.NumberTheory.Transcendence.Geo.Proj.Bertini
import OAI.NumberTheory.Transcendence.Geo.Proj.BaseChange

/-! Adapt the framing and Bertini argument of OpenAI/math
MumfordTate/M/FamSeed to the relative cylinder. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.Affine
open AlgebraicGeometry CategoryTheory Limits Filter
open OAI.NumberTheory.Transcendence Spread Spread.Tower IteratedPeriods
set_option maxHeartbeats 2200000
namespace Pencil
open ProjectiveLine SFT Set Disk.Layers
open Scheme.Hom IsLocalRing LineBundle

variable {R : Type} [CommRing R] (M : AffineCompactification R)

theorem central_section (n : ℕ) (hn : 2 ≤ n) :
    ∃ (L : (ambient M).X.Line) (b : (ambient M).X.Raw),
      L.IsVeryAmple (ambient M).π ∧ L.Reg b ∧
      (∀ z, IsUnit (b z) ↔ z ∈ range (enter M).hom) ∧
      (∀ z, z ∉ range (enter M).hom → b z ∈ maximalIdeal ((ambient M).X.Os z) ^ n) := by
  obtain ⟨ι,fin,e,i,he,h⟩ := chart_full M
  let L := e.lineMap (PSpace.O1 ι)
  have ha : L.IsVeryAmple (ambient M).π := ⟨ι,fin,e,inferInstance,.refl _⟩
  let w := e.rawMap (PSpace.X i)
  have hw : L.Reg w := (PSpace.reg_X i).pull e
  have hu (z) : IsUnit (w z) ↔ z ∈ range (enter M).hom := by
    unfold w
    rw [isUnit_rawMap,PSpace.isUnit_X,h]
  refine ⟨L ^ n,w ^ n,ha.pow (by omega),hw.pow n,fun z =>
    (isUnit_pow_iff (by omega : n ≠ 0)).trans (hu z),?_⟩
  exact fun z hz => Ideal.pow_mem_pow (mt (hu z).mp hz) _

variable {K : Type} [Field K] [CharZero K] (P : AffineCompactification K)

theorem transverse {L : (ambient P).X.Line} (h : L.IsVeryAmple (ambient P).π) :
    ∃ g, L.Reg g ∧ IsAffineOpen ((ambient P).X.unitOpen g) ∧
      ∃ I : (ambient P).X.IdealSheafData, (∀ z, I.stalk z = Ideal.span {g z}) ∧
        (ambient P).π.SNC (fun j => Option.elim j I (withMarkers P)) := by
  have := projective P
  have := IsProjective.isProper (ambient P).π
  have : CompactSpace (ambient P).X :=
    QuasiCompact.compactSpace_of_compactSpace (ambient P).π
  have := quasiSeparatedSpace_of_quasiSeparated (ambient P).π
  have hsnc := marker_snc P (Sp.map (algebraMap ℚ K))
  obtain ⟨ι,_,s,hs,e⟩ := isVeryAmple_iff.mp h
  let := Fintype.ofFinite ι
  obtain ⟨c,hc⟩ := (hsnc.bertini (reg_zero L) hs.reg
    (hs.hasCoords.jetSeparatesAt (ambient P).π)).exists
  simp only [zero_add] at hc
  have rg := (ambient P).π.reg_sum_spCoord hs.reg c
  exact ⟨_,rg,h.isAmple.isAffineOpen (ambient P).π rg,hc⟩

#print axioms central_section
#print axioms transverse
end Pencil
end AbsoluteHodge.Bridge.Affine
