module
public import Bridge.CuspSmoothFiltered
public import OAI.NumberTheory.Transcendence.MumfordTate.Refine.ClosedPair

/-! The filtered smooth complex for the full intersection cube of an SNC
boundary, including the ambient variety in cubical degree zero. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.Disk.Shore.Compact
open AlgebraicGeometry CategoryTheory Opposite
open OAI.NumberTheory.Transcendence Cell Geo Analytic PlotCat Betti
set_option maxHeartbeats 3100000
attribute [local implicit_reducible] SnPair.openF
attribute [local irreducible] CxSh.god CxSh.Hom.rg CxSh.Arrow.rg Cx.Hom.H
variable {K : Type} [Field K] {s : K →+* ℂ} {i p : ℤ}
    {ι : Type} [LinearOrder ι] [Fintype ι]
    {X : Cube ι ⥤ SchFT K}
    {D : ι → (X.obj Cube.empty).X.IdealSheafData}
    (h : Cube.IsClosedCube X D) (hs : (X.obj Cube.empty).π.SNC D)
    (hp : IsProjective (X.obj Cube.empty).π)
local notation "AF" => SFT.anPlotFunctor (Sp.pt s)

def compactCube (X : Cube ι ⥤ SchFT K) (sm : ∀ a, Smooth (X.obj a).π)
    (pr : ∀ a, IsProjective (X.obj a).π) : Cube ι ⥤ SNC K where
  obj a := SnPair.compact (X.obj a)
  map f := SnPair.compactMap (X.map f)
  map_id a := SnPair.Hom.ext (X.map_id a)
  map_comp f g := SnPair.Hom.ext (X.map_comp f g)

variable [Geo.HodgeComparison]
include h hs hp

theorem cube_smooth_filtered {x : (Cube.cell X).HB (Sp.pt s) ℂ i}
    (hx : x ∈ (Cube.cell X).F s i p) :
    ∃ w, ((Cube.cell X).cohNat (viaRestrictSmooth AF ℂ)).H i x =
      ((Cube.cell X).cohNat (viaIntegration AF)).H i
        (((Cube.cell X).cohNat ((smoothLift p).whisker (AF).op)).H i w) := by
  have hz := (ZigComparison.zigs (Cube.cell X) (Sp.pt s) ℂ i).zig_betSh x
  let Y := compactCube X (h.smooth hs) (h.projective hp)
  have e : (Cube.cell Y).snCell ≅ Cube.cell X :=
    (Cube.cellMapIso Y (SnPair.openF (Sp K))).symm
  obtain ⟨y,hy⟩ := of_sn_filtered_hol (A := Cube.cell Y) e hz hx
  exact cell_smooth_filtered (h.smooth hs) hz hy

theorem closed_pair_filtered {Z : SchFT K} {j : Z ⟶ X.obj Cube.empty} [Mono j]
    (hf : Cube.Factors X j) {x : (pair j).HB (Sp.pt s) ℂ i} (hx : x ∈ (pair j).F s i p) :
    ∃ w, ((Cube.cell X).cohNat (viaRestrictSmooth AF ℂ)).H i
        (pullB (Sp.pt s) ℂ i (Cube.toPair X j hf) x) =
      ((Cube.cell X).cohNat (viaIntegration AF)).H i
        (((Cube.cell X).cohNat ((smoothLift p).whisker (AF).op)).H i w) :=
  cube_smooth_filtered h hs hp (pullB_mem_F (Cube.toPair X j hf) hx)

#print axioms closed_pair_filtered
end AbsoluteHodge.Bridge.Disk.Shore.Compact
