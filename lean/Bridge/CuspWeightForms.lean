module

public import OAI.NumberTheory.Transcendence.Geo.Deligne.WeightBounds
public import OAI.NumberTheory.Transcendence.Geo.Analytic.PeriodIntegration
import OAI.NumberTheory.Transcendence.Geo.An.Smooth
import OAI.NumberTheory.Transcendence.Geo.Analytic.DrCmpProof

/-! The relative class below the middle weight has a representative
with identically zero ambient form, via the genuine relative de Rham
comparison and the exact sequence of the mapping fiber. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.Disk.Shore.Compact
open OAI.NumberTheory.Transcendence Cell Geo Analytic Form Betti
open AlgebraicGeometry CategoryTheory
open TopologicalSpace (MetrizableSpace)
set_option maxHeartbeats 2900000

theorem lower_forms {X D : Type} [TopologicalSpace X] [Plots X] [TopologicalSpace D] [Plots D]
    [CManifold X] [MetrizableSpace X] [CManifold D] [MetrizableSpace D]
    {i : ℤ} {f : C(D,X)} (hf : ∀ z, SmoothAt f z) {x : relCohom ℂ f i}
    (h : πH ℂ f i x = 0) :
    ∃ β : Form D, β.HasDeg (i-1) ∧ d β = 0 ∧
      (relRestrictSmooth ℂ f hf).H i x = relIntegralClass f hf i 0 β := by
  let := SmoothResolution.assemblyStep
  let := DrCmp.assemblyStep
  obtain ⟨y,rfl⟩ := (relDrIso f hf i).surjective x
  rw [π_relDrIso,map_eq_zero_iff _ (drIso X i).injective] at h
  obtain ⟨v,hv⟩ := ((Cx.fiber.les (pullGlobalCx f hf)).left (sub_add_cancel i 1) y).mp h
  obtain ⟨z,hz,rfl⟩ := Cx.cl_surj v
  have db := (cycle_iff (-z)).mp hz.neg
  have e : y = relCls f hf i 0 (val (-z)) := by
    rw [← hv,Cx.fiber.δ_cl (sub_add_cancel i 1) hz,Cx.reindex_refl,relCls,relTerm,term_val,map_zero]
  refine ⟨val (-z),hasDeg_val _,db,?_⟩
  rw [e]
  exact restrictSmooth_relDrIso_cls i (map_zero _) ((map_zero _).trans db.symm)

variable {K : Type} [Field K] [Geo.Mixed] {s : K →+* ℂ} {i : ℤ}
    {X D : SchFT K} [Smooth X.π] [Smooth D.π] [IsProjective X.π]
    (f : D ⟶ X)
local notation "j" => f.an (Sp.pt s)

theorem pair_weight_forms {x : (pair f).HB (Sp.pt s) ℂ i}
    (hx : x ∈ (pair f).W s ℂ i (i-1)) :
    ∃ β : Form (D.pt (Sp.pt s)), β.HasDeg (i-1) ∧ d β = 0 ∧
      (relRestrictSmooth ℂ j (smoothAtAn _ f)).H i (pairB (Sp.pt s) ℂ i f x) =
        relIntegralClass j (smoothAtAn _ f) i 0 β := by
  have h := pullB_mem_W (inCone (singleMap f)) hx
  rw [projective_W_bot s ℂ X (show i-1 < i by omega), Submodule.mem_bot] at h
  have hX : MetrizableSpace (X.pt (Sp.pt s)) := (drGood_an s (Y := X)).2
  have hD : MetrizableSpace (D.pt (Sp.pt s)) := (drGood_an s (Y := D)).2
  apply lower_forms
  rw [πH_pairB,h,map_zero]

#print axioms pair_weight_forms
end AbsoluteHodge.Bridge.Disk.Shore.Compact
