module
public import Bridge.K1Coordinates
public import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.ChangeSlot
public import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.FixedScaleAccuracy

@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.K1
open OAI.NumberTheory.Transcendence PeriodBounds HodgeBounds CompositeHeights
open ShearCalibration Equiv Filter Arena Schanuel.Circuit Schanuel.CAT
open scoped Alphabet
set_option maxHeartbeats 2300000
attribute [local instance] OriginalSpaceLaws.holds Arena.Facts.holds

variable [Digit] {V : Chapel} {I : Type} {a : Hour V I} {b : TestBlocks V}
    {W : WindingLayout b a} {e : ℕ+} {t : Tent V} {i : I} {p : a.Choice i}
    {u : t.Seat} {m : W.LoopData t e} {c : b.Cast p u} {F : ThermalInput}
    [F.Policy] [Fact (FlagTests.FlagTemplateLaws F.C)] {r : F.SynchronizedShift F.A}
    {J η C δ ε : ℝ} {L : ℕ} {f : MarkingTests V F.A} {d : ∀ j, F.A (W.Tag j)}


open SurfaceMetric
open scoped UpperHalfPlane
variable {E : ArchCharts V} {D : ℝ}


open Metric Topology

theorem node_edges_large (t : Tent V) {H : ℝ} (pos : 0 < H) :
    ∀ᶠ C : ℝ in atTop, ∀ᶠ k : ℝ in atTop,
    ∀ {I : Type} {a : Hour V I} {i : I} {p : a.Choice i} (u : t.Seat),
      a.AdmissibleStage t.m → a.TunedIn p t.g →
      ‖MarkedSystems.Puiseux.q u.z‖ = Real.exp (-(H*k)) →
      ∀ b : TestBlocks V, NodeEdges p u k C b := by
  filter_upwards [t.g.bound t.m,eventually_ge_atTop (H+1)] with C bd hi
  have grow := Real.tendsto_exp_atBot.comp
    (tendsto_neg_atTop_atBot.comp (tendsto_id.const_mul_atTop pos))
  have tiny := grow.eventually (gt_mem_nhds (lt_min t.g.positive t.m.size_pos))
  have ne : 0 < t.g.δ/2 := half_pos t.g.positive
  have gap := (grow.const_mul (2 * t.m.C)).eventually
    (gt_mem_nhds (by rw [mul_zero]; exact ne : 2*t.m.C*0 < t.g.δ/2))
  filter_upwards [eventually_ge_atTop 1,tiny,gap] with k hk small good I a i p u stage tuned eq b j l n
  let w := MarkedSystems.Puiseux.q u.z
  have hw : ‖w‖ < min t.g.δ t.m.size := eq.trans_lt small
  have low : Real.exp (-C*k) ≤ ‖w‖/2 := by rw [show ‖w‖ = _ from eq]; exact sector_clear hk hi
  have half : ‖w‖/2 ≤ ‖w‖ := half_le_self (norm_nonneg _)
  have balls : Real.exp (-C*k) ≤ min t.g.δ (min (‖w‖/2) t.m.size) :=
    le_min ((low.trans half).trans (lt_min_iff.mp hw).1.le)
      (le_min low ((low.trans half).trans (lt_min_iff.mp hw).2.le))
  have sep : 2*t.m.C*‖w‖ ≤ t.g.δ/2 := by rw [show ‖w‖ = _ from eq]; exact le_of_lt good
  have wall := tuned.clearance stage t.fit u.gs u.mw (b.key j) l
  exact ⟨bd a stage p u.ms u.mw _ l _,bd a stage p u.ms u.mw _ l _,
    (ball_subset_ball balls).trans (wall _),(ball_subset_ball balls).trans (wall _),
    (low.trans (div_le_div_of_nonneg_right (lt_min_iff.mp hw).1.le zero_le_two)).trans
      (tuned.gap stage u.gs u.mw (.inr sep) (b.key j) l n).le⟩

#print axioms node_edges_large
end AbsoluteHodge.Bridge.K1
