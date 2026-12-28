module
public import Bridge.PathCup
public import Bridge.ReadingEdge

/-! Transport on the top relative group rescales the trace by a single
nonzero rational number. The same multiplier works for all columns.
No orientation choice on the total space of the path is needed. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.Affine.Pencil.Walk
open AlgebraicGeometry CategoryTheory Filter Topology Set
open OAI.NumberTheory.Transcendence Betti IteratedPeriods
open PeriodBounds PeriodBounds.MarkedSystems PeriodBounds.GeometricFamilies
set_option maxHeartbeats 2100000
attribute [local instance] AnRegular.assembled Poincare.assembled StiffGeometry.assembled

variable {W : Hall} {I : Type} [Fintype I] [DecidableEq I] [Nonempty I]
    (M : AffineCompactification W.A) (b : Marking W I (Cell.single M.U) M.d)
local notation "D₀" => overMark M W.zero

abbrev basepath (q : C(↑unitInterval,W.Mark)) := (W.seat.comp W.loc).comp q

abbrev trAt (y : W.Mark) :=
  traceMap ℚ ((D₀).bdryAlg.an (W.seat (W.loc y))) (M.j.an (W.seat (W.loc y))) M.d

abbrev trOn (q : C(↑unitInterval,W.Mark)) (t : unitInterval) :=
  trAt M (q t) ∘ₗ takePair (basepath q) (D₀).bdryAlg t (2*(M.d:ℤ))

theorem eval_bij (q : C(↑unitInterval,W.Mark)) (t : unitInterval) (i : ℤ) :
    Function.Bijective (takePair (basepath q) (D₀).bdryAlg t i) :=
  takePair_bijective (basepath q) M (D₀).u t i

include b in
theorem one_at (y : W.Mark) : ∃ v, trAt M y v = 1 := by
  let t := Classical.arbitrary I
  let F := overMark M y
  let u := coordinates M b rfl y (Pi.single t 1)
  have h := ((marked_open_pair M).compactPair F.s).dualPair_shrink
    (show (M.d:ℤ)+M.d=2*M.d by omega)
    F.open_pair F.bdryRep rfl (.id _) rfl (fun _ => .id) (classes M b y t) u
  rw [pullH_id] at h
  refine ⟨_,h.trans ?_⟩
  change F.middle_dual ℚ rfl u (classes M b y t) = 1
  unfold u
  rw [read_coordinate,Pi.single_eq_same]

include b in
theorem one_on (q : C(↑unitInterval,W.Mark)) (t : unitInterval) :
    ∃ v, trOn M q t v = 1 := by
  obtain ⟨v,e⟩ := one_at M b (q t)
  obtain ⟨w,hw⟩ := (eval_bij M q t _).surjective v
  exact ⟨w,(congrArg (trAt M (q t)) hw).trans e⟩

variable (pc : PathConnectedSpace (M.U.pt (W.seat (W.loc W.zero))))

include b pc in
theorem trace_bij (y : W.Mark) : Function.Bijective (trAt M y) := by
  let q := (PathConnectedSpace.somePath W.zero y).toContinuousMap
  have e : q 0 = W.zero := (PathConnectedSpace.somePath W.zero y).source
  have k : q 1 = y := (PathConnectedSpace.somePath W.zero y).target
  have first : Function.Bijective (trAt M (q 0)) := by
    rw [e]
    exact ((marked_open_pair M).compactPair (D₀).s).traceMap_bijective ℚ
  have h : Function.Bijective (trOn M q 0) := first.comp (eval_bij M q 0 _)
  have t := (one_dim _ _ h (one_on M b q 1)).1
  rw [← k]
  exact ((eval_bij M q 1 _).of_comp_iff _).mp t

include b pc in
theorem proportional (q : C(↑unitInterval,W.Mark)) (s t : unitInterval) :
    ∃ c : ℚ, c ≠ 0 ∧ ∀ w, trOn M q t w = c * trOn M q s w :=
  (one_dim (trOn M q s) (trOn M q t)
    ((trace_bij M b pc (q s)).comp (eval_bij M q s _)) (one_on M b q t)).2

#print axioms proportional
end AbsoluteHodge.Bridge.Affine.Pencil.Walk
