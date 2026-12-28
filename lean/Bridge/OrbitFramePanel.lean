module
public import Bridge.OrbitFrameScreen
public import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.HorizontalFlags

/-! Sound panels supply the required motion both for any fixed de Rham
tape transferred by the period matrix and for the actual Hodge tape. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.OrbitFrame
open Matrix Filter
open OAI.NumberTheory.Transcendence
open PeriodBounds PeriodBounds.MarkedSystems PeriodBounds.FlagInterpolation

variable {W : Hall} {n : Type} [Fintype n] [DecidableEq n]
    {p : ℕ} [Fact p.Prime] {Y : Panel p W n}

theorem Moves.const (F : Tape ℂ n) : Moves (W := W) (fun _ => F) := by
  intro m g x _ _
  refine ⟨fun _ => 1,rfl,fun _ _ => analyticAt_const,?_⟩
  exact Eventually.of_forall fun _ => push_one _

theorem Moves.period (h : Y.Sound) (F : Tape ℂ n) :
    Moves (fun s => push (Y.P s).val F) := by
  intro m g x hg _
  exact motion_of_chart (C := fun z => (Y.P (g z)).val) (Y.P (g x)).isUnit
    (fun i j => (h.analyticAt hg).op_apply i j) (G := F) (Eventually.of_forall fun _ => rfl)

theorem Moves.hodge (h : Y.Sound) : Moves (fun s => (Y.fiber s).F) := by
  intro m g x hg _
  obtain ⟨a,ha⟩ := (Y.fiber (g x)).opposed.topF
  obtain ⟨b,hb⟩ := (Y.fiber (g x)).opposed.botF
  have anti := (Y.fiber (g x)).opposed.antiF
  have hf : Fits (a.natAbs + b.natAbs) (Y.fiber (g x)).F :=
    ⟨anti,top_unique (ha ▸ anti (show -((a.natAbs + b.natAbs : ℕ):ℤ) ≤ a by omega)),
      bot_unique (hb ▸ anti (show b ≤ ((a.natAbs + b.natAbs : ℕ):ℤ) + 1 by omega))⟩
  apply motion_of_lifts (F := fun y => (Y.fiber (g y)).F) (x := x) hf (fun y => (Y.fiber (g y)).opposed.antiF)
    (fun y i => h.rank_F i (g y) (g x))
  intro i v hv
  obtain ⟨s,hs,he,_⟩ := (h.horizontal g x hg.cont hg.hol).lift i v hv
  exact ⟨s,hs.hol,hs.mem,he⟩

end AbsoluteHodge.Bridge.OrbitFrame
