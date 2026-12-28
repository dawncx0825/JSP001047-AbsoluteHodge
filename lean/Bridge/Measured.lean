module
public import Bridge.CommonTransfer
public import FixedBridge.Ready

/-! The measurement and geometric input suffice for both comparisons. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge
open Matrix AlgebraicGeometry OAI.NumberTheory.Transcendence Groups Arith.Local MumfordTate

structure Measured (geo : GeoPred) (t : Sys ⊥ Unit) : Prop where
  closed : GeoClosed geo
  measure : M.Measures geo t B.BAppend
  tate : t.EtTate
  square : B.TateSquare t
  deRham : AllRat geo (fun _ _ _ X => X.IsDeRham)
  perm : ∀ (L : IntermediateField ℚ ℂ) [NumberField L] [DecidableEq (L →+* ℂ)],
    ∃ (A : Sys ⊥ (L →+* ℂ)) (d : (L →+* ℂ) → L), geo ⊥ A ∧ (periodEtale A).ArtinSystem d

theorem Measured.comparison {geo : GeoPred} {t : Sys ⊥ Unit} (h : Measured geo t) :
    ComparisonInputs geo t where
  closed := h.closed
  measure := h.measure.trivial
  etale X hx := (h.deRham X hx).etale
  perm := h.perm
  fixed X hx := rationalPeriods_of_fixed _
    (B.Fixed.assembled geo t h.closed h.tate h.measure h.square h.deRham X hx)

end AbsoluteHodge.Bridge
