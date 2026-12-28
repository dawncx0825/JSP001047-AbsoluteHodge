module
public import Bridge.IsolatedTarget
public import InfinityBridge.Relative

/-! Instantiate the archimedean and polarization arguments with their
upstream assembly, leaving the input on mixed Hodge structures visible. -/
@[expose] public section
namespace AbsoluteHodge.Bridge
open OAI.NumberTheory.Transcendence Groups MumfordTate

theorem mixed_lifts (hmix : Geo.Mixed) (h : IsolatedDescent) : HasLifts := by
  let : ArchTheory := ArchTheory.assembledFromMixed hmix
  let : HodgePolar := HodgePolar.assembledFromMixed hmix
  exact lifts_of_isolated h

theorem mixed_target (hmix : Geo.Mixed) (pp : Deep.PP) [pp.Basic]
    (hm : M.Measures (Geometric pp) tateSys B.BAppend) (h : IsolatedDescent) :
    JSP001047 := basic_target pp hm (mixed_lifts hmix h)

end AbsoluteHodge.Bridge
