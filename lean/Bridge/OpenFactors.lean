module
public import Bridge.OpenCube
public import OAI.NumberTheory.Transcendence.IteratedPeriods.AffineCompactification
import OAI.NumberTheory.Transcendence.Geo.Point.Section
import OAI.NumberTheory.Transcendence.Geo.Smooth.Reduced

/-! Compare the actual boundary after changing the base with the cube
of the base changed compactification. No reducedness of the union is needed. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.Disk.Shore.Compact
open AlgebraicGeometry CategoryTheory Opposite Set
open OAI.NumberTheory.Transcendence Cell Geo Analytic PlotCat Betti IteratedPeriods
open Scheme.IdealSheafData
set_option maxHeartbeats 200000
section
variable {ι K : Type} [Field K] {X : Cube ι ⥤ SchFT K}
    {D : ι → (X.obj Cube.empty).X.IdealSheafData}
    (h : Cube.IsClosedCube X D) (hs : (X.obj Cube.empty).π.SNC D)
    {Z : SchFT K} (j : Z ⟶ X.obj Cube.empty)
    (cl : IsClosedImmersion j.hom)

include h hs cl in
theorem factors_of_range (eq : range j.hom =
    ⋃ a, range (X.map (Cube.stop (Cube.one a))).hom) : Cube.Factors X j := by
  intro a
  have sm := h.smooth hs (Cube.one a)
  have red := Smooth.isReduced (X.obj (Cube.one a)).π
  exact SFT.exists_lift_of_reduced (X.map (Cube.stop (Cube.one a))) j
    ((subset_iUnion _ a).trans eq.ge)

end
variable {R K : Type} [CommRing R] [Field K] (M : AffineCompactification R) (u : R →+* K)

abbrev boundMap := M.bar.closedImm (vanishingIdeal M.j.hom.opensRange.compl)
abbrev boundBC := (boundMap M).baseChange (Sp.map u)
local notation "N" => (M.baseChange u)
local notation "j" => boundBC M u

theorem boundBC_closed : IsClosedImmersion (j).hom :=
  MorphismProperty.of_isPullback (P := @IsClosedImmersion)
    (SFT.comm_baseChange (boundMap M) (Sp.map u)).pb inferInstance

theorem boundBC_union : range (j).hom =
    ⋃ a, range ((N).cube.map (Cube.stop (Cube.one a))).hom := by
  unfold boundBC
  rw [SnPair.range_pullback (SFT.comm_baseChange (boundMap M) (Sp.map u)).pb]
  have eq : range (boundMap M).hom = (range M.j.hom)ᶜ := by
    rw [boundMap,SFT.closedImm_hom,range_subschemeι,coe_support_vanishingIdeal]
    rfl
  rw [eq]
  apply Set.ext
  intro x
  erw [mem_preimage,mem_compl_iff,M.range,not_forall,mem_iUnion]
  apply exists_congr
  intro i
  erw [not_not,(N).isClosedCube.range_axis]
  change _ ↔ x ∈ ((M.D i).comap (M.bar.cart (Sp.map u)).hom).support
  erw [support_comap]
  rfl

theorem boundBC_factors : Cube.Factors (N).cube (j) :=
  factors_of_range (N).isClosedCube (N).snc (j) (boundBC_closed M u) (boundBC_union M u)

#print axioms boundBC_factors
end AbsoluteHodge.Bridge.Disk.Shore.Compact
