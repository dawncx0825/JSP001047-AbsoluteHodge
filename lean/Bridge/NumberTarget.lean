module
public import Bridge.OpenLineTarget
public import ComparisonBridge.Full

/-! The two period comparisons over the algebraic numbers. -/
@[expose] public section
namespace AbsoluteHodge.Bridge
open OAI.NumberTheory.Transcendence Groups MumfordTate

theorem over_algebraic_numbers : AlgebraicCase := by
  let : Deep.AbsoluteComparison := Deep.AbsoluteComparison.assembled
  exact basic_algebraic Deep.comparisonPP (M.MeasuredB.assembled Deep.comparisonPP)

theorem absolute_of_lifts (h : HasLifts) : JSP001047 :=
  (target_of_lifts h).mpr over_algebraic_numbers

theorem absolute_of_line (h : OpenLineIsolation) : JSP001047 :=
  absolute_of_lifts (open_line_lifts Geo.Mixed.assembled h)

end AbsoluteHodge.Bridge
