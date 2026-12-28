module
public import Bridge.OrbitRealPairCorner
public import Bridge.OrbitRealTaylor
public import Bridge.OrbitRealPad
public import OAI.NumberTheory.Transcendence.Geo.An.Set

/-! The central closed support: two copies of the affine open, joined
along the vertical boundary. Keep the copy over infinity as part of E. -/
@[expose] public noncomputable section
set_option maxHeartbeats 760000
namespace AbsoluteHodge.Bridge.Disk.Layers.Front
open AlgebraicGeometry CategoryTheory Limits Set ProjectiveLine SFT Topology
open OAI.NumberTheory.Transcendence MumfordTate.M Betti Cultivation

variable {d : ℕ} (F : Front d)

abbrev bdry : Set (F.X.pt ratCx) := F.X.anSet ratCx (F.U : Set _)ᶜ
abbrev special : Set (F.pad.X.pt ratCx) := F.pad.X.anSet ratCx (F.pad.U : Set _)ᶜ

def away : F.pad.X.X.Opens := (ProjectiveLine.π F.X.X ⁻¹ᵁ F.U) ⊓ chart F.X.X 0
abbrev aside : Set (F.pad.X.pt ratCx) := F.pad.X.anSet ratCx (F.away : Set _)ᶜ

def atZero : F.X ⟶ F.pad.X := ⟨center F.X.X 0,by simp [pad,extendX]⟩

instance : IsClosedImmersion F.atZero.hom :=
  inferInstanceAs (IsClosedImmersion (center F.X.X 0))

theorem with_zero (x : F.X.pt ratCx) :
    (F.atZero.an ratCx x).val = mkPt 0 x.val 0 := center_pt _ _

theorem corner : Slide.Corner F.bdry F.aside F.special (F.atZero.an ratCx) := by
  refine ⟨fun _ h hn => h hn.1,?_,?_,?_⟩
  · intro x hx
    have h : (F.atZero.an ratCx x).val.support ∈ chart F.X.X 1 := hx.2
    erw [with_zero,support_mkPt_iff zero_ne_one] at h
    exact not_isUnit_zero h
  · intro x
    change ¬ ((ProjectiveLine.π F.X.X) (F.atZero.an ratCx x).val.support ∈ F.U ∧
       (F.atZero.an ratCx x).val.support ∈ chart F.X.X 0) ↔ x.val.support ∉ F.U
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

theorem special_support {σ : Type} [Fintype σ] (A : Trial F.pad σ)
    {c : Bubble σ} (j : Arc.BoundaryJet c) :
    F.special = {z | ¬IsUnit ((Cusp.zero F.pad.X).rawMap
      (Ambient.Centered.naive A c) z.val.support)} := by
  ext z
  exact not_congr (Ambient.Centered.central_support A j _).symm

theorem closed_regular [AnRegular] {Y : SchFT ℚ} {B : Set Y.X} (h : IsClosed B) :
    BettiRegular (Y.anSet ratCx B) := by
  let J := Scheme.IdealSheafData.vanishingIdeal (⟨B,h⟩ : TopologicalSpace.Closeds Y.X)
  have hr : range (Y.closedImm J).hom = B := by
    have e := Scheme.Hom.support_ker (Y.closedImm J).hom
    rw [Y.ker_closedImm, (Y.closedImm J).hom.isClosedMap.isClosed_range.closure_eq] at e
    exact e.symm.trans (Scheme.IdealSheafData.coe_support_vanishingIdeal _)
  rw [← (Y.closedImm J).range_an_eq ratCx hr]
  exact ((Y.closedSub J).bettiRegular ratCx).homeomorph
    ((Y.closedImm J).isEmbedding_an ratCx).toHomeomorph

theorem corner_bijective [AnRegular] (R : Type) [Ring R] (i : ℤ) :
    Function.Bijective (F.corner.read R i) :=
  F.corner.read_bijective R i (F.atZero.isClosedEmbedding_an ratCx)
    (isClosed_anSet ratCx F.U.isOpen.isClosed_compl)
    (isClosed_anSet ratCx F.away.isOpen.isClosed_compl)
    (F.X.bettiRegular ratCx) (closed_regular F.pad.U.isOpen.isClosed_compl)
    (closed_regular F.away.isOpen.isClosed_compl) (closed_regular F.U.isOpen.isClosed_compl)

end AbsoluteHodge.Bridge.Disk.Layers.Front
