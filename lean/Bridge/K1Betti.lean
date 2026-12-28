module
public import Bridge.K1BettiAux
import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.CompositeHeights.Hold
import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.PuiseuxBounds.Stock

/-! Realize both parts of the vertex winding rule for an arbitrary
packet, marked sector and auxiliary vector. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.K1
open OAI.NumberTheory.Transcendence PeriodBounds HodgeBounds CompositeHeights
open VolumeComparison Puiseux
open scoped Alphabet

theorem betti_match [Digit] {V : Chapel} {I : Type} {a : Hour V I}
    {B : TestBlocks V} (L : WindingLayout B a) : L.BettiMatch := by
  intro t i p e m D house tuned valid u c
  have normal : V.sheet = none ∨ t.normalize = true := by
    cases he : t.normalize
    · exact .inl (house.isClassic he)
    · exact .inr rfl
  refine ⟨?_,rfl,?_⟩
  · intro j k n x hx
    let r := m.rig.startsAt j _ (t.g.has_node _ k n)
    have motion := (PuiseuxBounds.Principle.of_prerequisites root_law).motion V.sheet
    have line := Reed.linesUp motion r normal x hx
    change (D.safe r (t.g.has_node _ k n) (u.audible e)).hear _ = p.σ _
    rw [Reed.Safe.hear_apply,line,eval_C]
  · intro j k
    choose A eq using fun n => (node_fiber D m.rig house c j k n).exists
    refine ⟨A,fun n => (eq n).symm,?_,?_⟩
    · exact initial_code D house m valid tuned c j k (A 0) (eq 0)
    · exact final_column D house m valid c j k _ (eq _)

theorem vertex_winding : WindingLayout.VertexWinding :=
  ⟨formal_wind,fun _ {_} {_} {_} {_} L => ⟨mark_transport L,telescope L,formal_match L,
    realization_estimate L,betti_match L⟩⟩

end AbsoluteHodge.Bridge.K1

