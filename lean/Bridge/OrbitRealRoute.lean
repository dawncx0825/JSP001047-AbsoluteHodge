module
public import Bridge.OrbitRealRestriction

/-! Equate pullback by the geometric return map with the continuation
of every marked basis vector along the lift of a loop. -/
@[expose] public noncomputable section
set_option maxHeartbeats 600000
namespace AbsoluteHodge.Bridge.Disk.Projection
open AlgebraicGeometry CategoryTheory
open OAI.NumberTheory.Transcendence MumfordTate.M PeriodBounds.MarkedSystems
open PeriodBounds.GeometricFamilies Betti Curves
open scoped unitInterval

variable {W : Hall} {X B S : Type} [TopologicalSpace X] [TopologicalSpace B]
    [TopologicalSpace S] {P : VanPacket X B} {g : C(S,P.good)}
    {l : C(S,W.Pt)} {Y : SchFT W.A}
    (D : Projection P g l Y) {n : ℤ}

theorem via_return {u v : P.good} (p : Path u v)
    (b : cohom ℚ (P.probe p.toContinuousMap) n) :
    pullH ℚ (P.route p) n (pullH ℚ (P.atFiber p.toContinuousMap 0 p.source) n b) =
      pullH ℚ (P.atFiber p.toContinuousMap 1 p.target) n b := by
  have e : pullH ℚ (P.back p).map n (pullH ℚ (P.atFiber p.toContinuousMap 0 p.source) n b) =
      b := by
    apply (P.bijective_atFiber ℚ n p.toContinuousMap 0 (.interval _) p.source).injective
    rw [← pullH_comp_apply,show (P.back p).map.comp _ = .id _ from
      ContinuousMap.ext (P.back p).left,pullH_id]
    rfl
  rw [VanPacket.route,pullH_comp_apply,e]

variable {t : S} (r : Path t t)
    (a : C(↑I,W.Mark)) (ha : ∀ i, W.loc (a i) = l (r i))

theorem transport {J : Type} (m : Marking W J (Cell.single Y) n) (j : J) :
    pullH ℚ (P.route (r.map g.continuous)) n
      (D.read t ((ha 0).trans (congrArg l r.source)) (m.b (a 0) j)) =
      D.read t ((ha 1).trans (congrArg l r.target)) (m.b (a 1) j) := by
  obtain ⟨u,hu⟩ := m.flat a j
  rw [← hu,← hu,← D.readPath_at r a ha u 0 r.source,← D.readPath_at r a ha u 1 r.target]
  exact via_return (r.map g.continuous) (D.readPath r a ha u)

theorem concat {s : S} {x y : W.Pt} (e : y = x) (h : x = l s)
    (v : (Cell.single Y).HB (W.seat y) ℚ n) :
    D.read s (e.trans h) v = D.read s h (Marking.remark e v) := by
  subst y
  rfl

theorem linear {s : S} {x : W.Pt} (h : x = l s) {J : Type} [Fintype J]
    (v : J → (Cell.single Y).HB (W.seat x) ℚ n) (c : J → ℚ) :
    D.read s h (∑ j, c j • v j) = ∑ j, c j • D.read s h (v j) := by
  subst x
  simp [read,Marking.remark]

end AbsoluteHodge.Bridge.Disk.Projection
