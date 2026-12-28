module

public import Bridge.CuspSmoothDiagram
public import Bridge.CuspPairHol
import OAI.NumberTheory.Transcendence.Geo.Analytic.DrCmpProof

/-! Integration of smooth forms representing the filtered Betti class. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.Disk.Shore.Compact
open AlgebraicGeometry CategoryTheory Opposite
open OAI.NumberTheory.Transcendence Cell Geo Analytic PlotCat Betti
set_option maxHeartbeats 3400000
attribute [local irreducible] CxSh.god CxSh.Hom.rg CxSh.Arrow.rg Cx.Hom.H

variable {K : Type} [Field K] {s : K →+* ℂ} {i p : ℤ}
local notation "AF" => SFT.anPlotFunctor (Sp.pt s)

theorem cell_smooth_filtered {A : Cell (SchFT K)} (hs : ∀ j, Smooth (A.X j).π)
    {x : A.HB (Sp.pt s) ℂ i} {z} (hz : Zig x z)
    {y} (hy : (A.cohNat (Holinc s p)).H i y = (A.cohNat (toHol s)).H i z) :
    ∃ w, (A.cohNat (viaRestrictSmooth AF ℂ)).H i x =
      (A.cohNat (viaIntegration AF)).H i
        ((A.cohNat ((smoothLift p).whisker (AF).op)).H i w) := by
  let := SmoothResolution.assemblyStep
  have hg : ∀ j, drGood .hol ((AF).obj (A.X j)) := fun j => by
    letI := hs j
    exact drGood_an s
  have hq : (A.cohNat ((filteredDiagram p).cx.intoRsections.whisker (AF).op)).Qiso := by
    refine A.qiso_cohNat fun j => ?_
    obtain ⟨_,_⟩ := hg j
    exact filteredInto_qiso p ((AF).obj (A.X j))
  obtain ⟨w,hw⟩ := (hq i).surjective ((A.cohNat (filteredComparison p s)).H i y)
  refine ⟨w, ((integration_zig AF A hg hz _).mp ?_).symm⟩
  have square :
      ((smoothInto .hol).whisker (AF).op).comp ((smoothLift p).whisker (AF).op) =
      ((filteredDiagram p).ι.rg.whisker (AF).op).comp
        ((filteredDiagram p).cx.intoRsections.whisker (AF).op) :=
    congrArg (fun u => u.whisker (AF).op) (smoothLift_square p)
  rw [A.cohNat_H_square square,hw,A.cohNat_H_square (filteredComparison_square p s),
    hy,← AddMonoidHom.comp_apply,← Cx.Hom.comp_H,← cohNat_comp,
    ordinaryComparison_augment]
  rfl

theorem pair_smooth_filtered [Geo.HodgeComparison] {X D : SchFT K}
    [Smooth X.π] [Smooth D.π] [IsProjective X.π] [IsProjective D.π]
    (f : D ⟶ X) {x : (pair f).HB (Sp.pt s) ℂ i} (hx : x ∈ (pair f).F s i p) :
    ∃ w, ((pair f).cohNat (viaRestrictSmooth AF ℂ)).H i x =
      ((pair f).cohNat (viaIntegration AF)).H i
        (((pair f).cohNat ((smoothLift p).whisker (AF).op)).H i w) := by
  have hz := (ZigComparison.zigs (pair f) (Sp.pt s) ℂ i).zig_betSh x
  obtain ⟨y,hy⟩ := pair_filtered_hol f hz hx
  have hs : ∀ j, Smooth ((pair f).X j).π := by
    rintro (_ | _)
    · exact ‹Smooth D.π›
    · exact ‹Smooth X.π›
  exact cell_smooth_filtered hs hz hy

#print axioms pair_smooth_filtered
end AbsoluteHodge.Bridge.Disk.Shore.Compact
