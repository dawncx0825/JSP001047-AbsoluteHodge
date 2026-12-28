module
public import Bridge.K1Betti
public import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.LoopAccuracy
public import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.Jet.Packet

/-! For each reference sector, use the given short marked routes at
the star to construct the actual Betti cast, with prescribed columns. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.K1
open OAI.NumberTheory.Transcendence PeriodBounds HodgeBounds CompositeHeights
open MarkedSystems Puiseux Metric Filter
open scoped Alphabet

variable [Digit] {V : Chapel} {I : Type} {a : Hour V I} {i : I} {p : a.Choice i}
    {B : TestBlocks V} {L : WindingLayout B a} {e : ℕ+} {t : Tent V}

structure OnCircle {u : t.Seat} (c : B.Cast p u) : Prop where
  starts (j) : c.y j = a.star p t.g u.s (B.key j)
  column (j k) : c.note j k = (t.matrices B j).col k
  steps (j k) (n : Fin (t.g.len (B.key j) k)) :
    LocalRadiusStep (B.f j).P.co t.g.δ (c.node j k n.castSucc) (c.node j k n.succ)

lemma circle_cast (acts : a.Acts p t.g) (B : TestBlocks V)
    (u : t.Seat) (hz : q u.z = t.g.c) : ∃ c : B.Cast p u, OnCircle c := by
  let y := fun j => a.star p t.g u.s (B.key j)
  have src (j) : a.At p (B.key j) u.s (q u.z) (y j) := hz.symm ▸ acts.at_star _ u.gs _
  choose r hr using fun j k => (acts.plays u.s u.gs (B.key j)).2 k
  have at_node (j k n) : (B.f j).P.co ((r j k).node n) =
      (a.place p u.s,a.node p t.g u.s (q u.z) (B.key j) k n) := by
    have hb : (B.f j).P.base (y j) = a.place p u.s := congrArg Prod.fst (src j)
    have hw : (B.f j).P.z (y j) = a.arg p (B.key j) (q u.z) := congrArg Prod.snd (src j)
    apply Prod.ext
    · exact ((r j k).over n).trans hb
    · refine ((r j k).coord n).trans ?_
      unfold y at hb hw
      rw [hb,hw]
      rfl
  exact ⟨⟨y,src,fun j k => (r j k).node,at_node,fun j k => (r j k).source⟩,
    fun _ => rfl,fun j k => (hr j k).2,fun j k => (hr j k).1⟩

lemma circle_step {u : t.Seat} {c : B.Cast p u} (h : OnCircle c)
    (j : B.B) (k : B.rank j) (n : Fin (t.g.len (B.key j) k)) :
    let x := c.node j k n.castSucc
    let y := c.node j k n.succ
    DirectedRadiusStep (B.f j).P.co t.g.δ x y ∧ DirectedRadiusStep (B.f j).P.co t.g.δ y x := by
  apply (h.steps j k n).self_of_nhds
  exact (congrArg Prod.fst (c.at_node j k n.castSucc)).trans
    (congrArg Prod.fst (c.at_node j k n.succ)).symm

end AbsoluteHodge.Bridge.K1

