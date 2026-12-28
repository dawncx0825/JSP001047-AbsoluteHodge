module
public import Bridge.SeedCylinderSNC
public import Bridge.OrbitRealCentralRead

/-! The corner of the moving central support at any complex point. -/
@[expose] public noncomputable section
set_option maxHeartbeats 1300000
namespace AbsoluteHodge.Bridge.Affine.Pencil
open AlgebraicGeometry CategoryTheory Limits Set ProjectiveLine SFT Topology
open OAI.NumberTheory.Transcendence MumfordTate.M Betti
open Disk.Layers
open scoped unitInterval

structure Fiber (A : Type) [CommRing A] where
  M : IteratedPeriods.AffineCompactification A
  s : (Sp A).pt ℂ
  u : Sp A ⟶ Sp ℚ

namespace Fiber
variable {A : Type} [CommRing A] (F : Fiber A)

abbrev X := F.M.bar
abbrev U := F.M.j.hom.opensRange
abbrev total := ambient F.M
abbrev bigOpen := extendOpen F.U

abbrev bdry : Set (F.X.pt F.s) := F.X.anSet F.s (F.U : Set _)ᶜ
abbrev special : Set (F.total.pt F.s) := F.total.anSet F.s (F.bigOpen : Set _)ᶜ

def away : F.total.X.Opens := (ProjectiveLine.π F.X.X ⁻¹ᵁ F.U) ⊓ chart F.X.X 0
abbrev aside : Set (F.total.pt F.s) := F.total.anSet F.s (F.away : Set _)ᶜ

def atZero : F.X ⟶ F.total := ⟨center F.X.X 0,by simp [total,ambient,Pencil.extendX]⟩

instance : IsClosedImmersion F.atZero.hom :=
  inferInstanceAs (IsClosedImmersion (center F.X.X 0))

theorem with_zero (x : F.X.pt F.s) :
    (F.atZero.an F.s x).val = mkPt 0 x.val 0 := center_pt _ _

theorem corner : Disk.Slide.Corner F.bdry F.aside F.special (F.atZero.an F.s) := by
  refine ⟨fun _ h hn => h hn.1,?_,?_,?_⟩
  · intro x hx
    have h : (F.atZero.an F.s x).val.support ∈ chart F.X.X 1 := hx.2
    erw [with_zero,support_mkPt_iff zero_ne_one] at h
    exact not_isUnit_zero h
  · intro x
    change ¬ ((ProjectiveLine.π F.X.X) (F.atZero.an F.s x).val.support ∈ F.U ∧
       (F.atZero.an F.s x).val.support ∈ chart F.X.X 0) ↔ x.val.support ∉ F.U
    erw [with_zero,← Scheme.pt.support_pt,π_pt_mkPt,and_iff_left (support_mkPt ..)]
  · intro z h
    by_cases ha : z ∈ F.aside
    · exact .inl ha
    have hz : z.val.support ∈ F.away := not_not.mp ha
    right
    rw [Hom.range_an]
    change z.val.support ∈ range (center F.X.X 0)
    rw [ProjectiveLine.range_zero]
    exact fun h1 => h ⟨hz,h1⟩

theorem closed_regular [AnRegular] {Y : SchFT A} {B : Set Y.X} (h : IsClosed B) :
    BettiRegular (Y.anSet F.s B) := by
  let J := Scheme.IdealSheafData.vanishingIdeal (⟨B,h⟩ : TopologicalSpace.Closeds Y.X)
  have hr : range (Y.closedImm J).hom = B := by
    have e := Scheme.Hom.support_ker (Y.closedImm J).hom
    rw [Y.ker_closedImm, (Y.closedImm J).hom.isClosedMap.isClosed_range.closure_eq] at e
    exact e.symm.trans (Scheme.IdealSheafData.coe_support_vanishingIdeal _)
  rw [← (Y.closedImm J).range_an_eq F.s hr]
  exact ((Y.closedSub J).bettiRegular F.s).homeomorph
    ((Y.closedImm J).isEmbedding_an F.s).toHomeomorph

theorem corner_bijective [AnRegular] (R : Type) [Ring R] (i : ℤ) :
    Function.Bijective (F.corner.read R i) :=
  F.corner.read_bijective R i (F.atZero.isClosedEmbedding_an F.s)
    (isClosed_anSet F.s F.U.isOpen.isClosed_compl)
    (isClosed_anSet F.s F.away.isOpen.isClosed_compl)
    (F.X.bettiRegular F.s) (F.closed_regular F.bigOpen.isOpen.isClosed_compl)
    (F.closed_regular F.away.isOpen.isClosed_compl) (F.closed_regular F.U.isOpen.isClosed_compl)

theorem special_eq :
    F.special = F.total.anSet F.s (range (enter F.M).hom)ᶜ := by
  change _ = F.total.anSet F.s ((enter F.M).hom.opensRange : Set _)ᶜ
  rw [enter_image]

#print axioms special_eq
#print axioms corner_bijective
end Fiber
end AbsoluteHodge.Bridge.Affine.Pencil
