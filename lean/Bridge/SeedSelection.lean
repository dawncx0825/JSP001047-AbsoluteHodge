module
public import Bridge.SeedApprox
public import Bridge.SeedDyadic
public import Bridge.SeedFactor
import OAI.NumberTheory.Transcendence.PeriodBounds.ReturnBounds.Heights.ProductInequalitiesProofs

/-! Selection on the complex side with a prescribed transcendental
coordinate. All further equations use one separated tuple and stage. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge
open OAI.NumberTheory.Transcendence.PeriodBounds.ReturnBounds

theorem selection_complex : SelectionAt ℂ := by
  intro ι _ x i hi
  obtain ⟨d,idx,r,hi0,h⟩ := SeedHaze.first i hi
  obtain ⟨s,κ,u,hd,hm,hκ,hs,hu,hb⟩ := SeedDyadic.choose_stage h.toRecurrentGap
  have inj : Function.Injective idx := h.toRecurrentGap.indep.injective.of_comp
  obtain ⟨s',hd',hm',e,he⟩ := SeedFactor.arch Heights.Replace.holds inj hκ hd hm hs
    (fun j _ => SeedHaze.haze h s hu hb j)
  exact ⟨d,idx,hi0,s',hd',hm',κ,e,he⟩

end AbsoluteHodge.Bridge
