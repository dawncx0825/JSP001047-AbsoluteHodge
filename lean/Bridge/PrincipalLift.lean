module
public import OAI.NumberTheory.Transcendence.GeometricPeriods.GermGeometry.PrincipalCover
public import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.EtaleMap
public import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.Shrinking
public import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.CompatibleMapsProofs
public import Mathlib.Analysis.Analytic.IsolatedZeros
public import Mathlib.Analysis.Normed.Module.Connected

/-! Lifting a path inside a principal open along a fixed marked chart. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.Disk
open OAI.NumberTheory.Transcendence PeriodBounds.MarkedSystems Topology Filter Metric Set

variable {H J : Hall} (f : Pass H J) (hf : f.Principal)

include hf in
theorem in_marked_chart {x y : J.Mark} (p : Path x y) (hx : x ∈ range f.lift)
    (hp : ∀ t, J.loc (p t) ∈ range f.pt) : y ∈ range f.lift := by
  obtain ⟨u,rfl⟩ := hx
  choose b hb using hp
  have cb : Continuous b := by
    apply continuous_def.mpr
    intro U hU
    have : b ⁻¹' U = (J.loc ∘ p) ⁻¹' (f.pt '' U) := by
      ext i
      change b i ∈ U ↔ J.loc (p i) ∈ f.pt '' U
      rw [← hb]
      refine ⟨fun h => ⟨_,h,rfl⟩,?_⟩
      rintro ⟨a,ha,e⟩
      exact hf.pt_injective e ▸ ha
    rw [this]
    exact ((f.offingPt hf.etale).isOpenMap U hU).preimage (J.loc.continuous.comp p.continuous)
  have bz : b 0 = H.loc u := hf.pt_injective (by rw [hb,p.source,f.loc_lift])
  let a := H.covering.liftPath ⟨b,cb⟩ u bz
  have eq : f.lift ∘ a = ⇑p := by
    apply J.covering.eq_of_comp_eq (f.lift.continuous.comp a.continuous) p.continuous _ 0
    · rw [Function.comp_apply,p.source,show a 0 = u from H.covering.liftPath_zero ..]
    · funext i
      have e : H.loc (a i) = b i := congrFun (H.covering.liftPath_lifts ⟨b,cb⟩ u bz) i
      simp only [Function.comp_apply,f.loc_lift,e,hb]
  exact ⟨a 1,(congrFun eq 1).trans p.target⟩

end AbsoluteHodge.Bridge.Disk
