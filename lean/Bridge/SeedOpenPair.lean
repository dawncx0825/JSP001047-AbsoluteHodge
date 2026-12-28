module
public import Bridge.SeedCentralRel
public import OAI.NumberTheory.Transcendence.Geo.PD.CompactPair
public import OAI.NumberTheory.Transcendence.Geo.Betti.PD

/-! The domain of the corner map is the dual of the actual ordinary
middle cohomology via the compact pair of the chosen open immersion. -/
@[expose] public noncomputable section
set_option maxHeartbeats 1300000
namespace AbsoluteHodge.Bridge.Affine.Pencil
open AlgebraicGeometry CategoryTheory Limits Set ProjectiveLine SFT Topology
open OAI.NumberTheory.Transcendence MumfordTate.M Betti
open Disk.Layers
open scoped unitInterval
namespace Fiber
variable {A : Type} [CommRing A] (F : Fiber A)

theorem closed_finite [AnRegular] {Y : SchFT A} {B : Set Y.X} (h : IsClosed B) :
    MVFinite (Y.anSet F.s B) := by
  let J := Scheme.IdealSheafData.vanishingIdeal (⟨B,h⟩ : TopologicalSpace.Closeds Y.X)
  have hr : range (Y.closedImm J).hom = B := by
    have e := Scheme.Hom.support_ker (Y.closedImm J).hom
    rw [Y.ker_closedImm, (Y.closedImm J).hom.isClosedMap.isClosed_range.closure_eq] at e
    exact e.symm.trans (Scheme.IdealSheafData.coe_support_vanishingIdeal _)
  rw [← (Y.closedImm J).range_an_eq F.s hr]
  exact ((Y.closedSub J).mvFinite F.s).homeomorph
    ((Y.closedImm J).isEmbedding_an F.s).toHomeomorph


theorem dim_open (x : F.M.U.X) : F.M.U.π.rdim x = F.M.d := by
  have := F.M.snc.smooth
  rw [← F.M.j.over, Scheme.Hom.rdim_comp, Scheme.Hom.rdim_of_etale,zero_add,F.M.rdim_eq]

lemma open_range : range (F.M.j.an F.s) = (range (subVal F.bdry))ᶜ := by
  rw [F.M.j.range_an]
  have e : range (subVal F.bdry) = F.bdry := Subtype.range_val
  rw [e]
  exact (compl_compl _).symm

variable [AnRegular]
theorem open_pair : CompactPair (subVal F.bdry) (F.M.j.an F.s) F.M.d where
  regular := F.X.bettiRegular F.s
  regular_bd := F.closed_regular F.U.isOpen.isClosed_compl
  embedding := IsEmbedding.subtypeVal
  openEmbedding := F.M.j.isOpenEmbedding_an F.s
  cover := F.open_range.ge
  disjoint := by rw [F.open_range]; exact disjoint_compl_right
  compact := by
    have := IsProjective.isProper F.M.bar.π
    exact F.M.bar.π.compactSpace_an F.s
  dim := fun x => F.dim_open _ ▸ F.M.U.π.hasDim_an x

variable [Poincare] (K : Type) [Field K] {i : ℤ}

def middle_dual (e : i = (F.M.d : ℤ)) :
    subH K F.bdry i ≃ₗ[K] Module.Dual K (cohom K (F.M.U.pt F.s) i) :=
  LinearEquiv.ofBijective _ (F.open_pair.isInverse K (F.X.mvFinite F.s)
    (F.closed_finite F.U.isOpen.isClosed_compl)
    (show i+i = 2*(F.M.d:ℤ) by omega)).bijective_right

#print axioms open_pair
#print axioms middle_dual
end Fiber
end AbsoluteHodge.Bridge.Affine.Pencil
