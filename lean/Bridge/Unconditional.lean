module
public import Geometry.Lift
public import EtaleBridge.Artin
public import OAI.NumberTheory.Transcendence.Geo.Deligne.PeriodOps

/-! Discharge the comparison hypotheses of the two reductions. -/
public section
namespace AbsoluteHodge.Bridge
open OAI.NumberTheory.Transcendence

theorem target_iff_conjugates : JSP001047 ↔ ConjugateAssertion := by
  let : Geo.HodgeComparison := Geo.HodgeComparison.assembled
  let : ArtinKit := ArtinKit.assembled
  let : Cell.Frames.PeriodBC := ⟨fun X s i => X.isBC_period s i⟩
  exact target_iff

theorem target_of_lifts (hl : HasLifts) : JSP001047 ↔ AlgebraicCase := by
  let : Geo.HodgeComparison := Geo.HodgeComparison.assembled
  let : ArtinKit := ArtinKit.assembled
  exact target_iff_algebraic hl

end AbsoluteHodge.Bridge
