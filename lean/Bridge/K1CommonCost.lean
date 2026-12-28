module
public import Bridge.K1CommonField
import OAI.NumberTheory.Transcendence.PeriodBounds.SweepEstimates.ColumnEnergiesProofs
import OAI.NumberTheory.Transcendence.PeriodBounds.SweepEstimates.ClampedSpeedsProofs
import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.ComplexProofs
import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.TailProofs
import OAI.NumberTheory.Transcendence.PeriodBounds.ThetaGates.PuncturedDomainsProofs
import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MetricMesh.ReferenceChartsProofs
public import Bridge.K1Edge
public import Bridge.K1Rank
/- Adapted from OpenAI/math, HodgeBounds/ProfileMarks.lean, Plays.solvent.
The height exponent is chosen before the batch and the square. -/
public section
namespace AbsoluteHodge.Bridge.K1
open OAI.NumberTheory.Transcendence PeriodBounds HodgeBounds Schanuel.Circuit Schanuel.MovingFlags
open SurfaceMetric Arena LimitStates Filter
attribute [local instance] FullBandLaws.holds Vec.Speed.holds Vec.MoreSpeed.holds
  Vec.Meter.holds Vec.Variations.holds StateSpace.ContragredientLaw.holds
  StateSpace.IntegerLaw.holds
set_option maxHeartbeats 1800000
variable [Digit] [Arena.Facts] {T : Type} [TopologicalSpace T] {P : MarkedLines T}
    {I : Type} [Fintype I] [DecidableEq I] {b : MarkedBlock P I} {E : ArchChart b}
    {N : ℕ}

theorem common_cost (h : E.Plays N) (small : P.SmallArea) (speed : ℕ → ℝ) (t : Therm) :
    ∀ᶠ d : ℝ in atTop,
    ∀ {α : Type} {B : Batch α} [B.VanishingBatch] [∀ i, (B.arena i).Spry]
      {k : LogScale B.U} {W : Square B t}, B.Trace k → Grid.Core Vec.gauge k N speed W →
      ∀ ε > 0, ∀ᶠ j in B.U, ∀ K,
        E.CalibrationBudget (k.height j) t (E.deposit W j K) (chime I W j K) d ε := by
  obtain ⟨C,hC,fld⟩ := common_field (Fintype.card I) speed
  obtain ⟨R,hR,gown⟩ := small
  filter_upwards [eventually_ge_atTop C,
      eventually_ge_atTop (Fintype.card I * (200 * t.width))] with d hdc hdm α B _ _ k W tr core ε hε
  obtain ⟨e,he,bud⟩ := fld Vec.Meter.canonical core
  have lb := (grid_inputs core).1
  have good := core.good (i:=(0,0)) (by simp [Grid.In])
  filter_upwards [bud, ArchChart.coins lb, good.maxwell, good.localized,
      he.eventually (gt_mem_nhds (div_pos hε hR))]
      with j bj cj mx l hei K
  refine
    { caps := fun _ => StateSpace.caps_restrict _ _
      mark := StateSpace.caps_restrict _ _
      change := fun _ _ _ => h.deposit_change cj ..
      lip := ?_
      price := ?_
      hit := ?_ }
  · intro u s
    obtain ⟨g,hg,-⟩ := gown u s
    have hk := tr.pos j
    exact ((h.bill s hg bj le_rfl).finite K).1.weaken (by gcongr)
  · intro u s
    obtain ⟨g,hg,hgr⟩ := gown u s
    refine ((h.bill s hg bj le_rfl).finite K).2.trans ?_
    have hp := div_pos (tr.log_pos j) (tr.pos j)
    have hj : e j ≤ ε/R * (Real.log (k.height j) / k.height j) := ((div_lt_iff₀ hp).mp hei).le
    refine (mul_le_mul hj hgr MeasureTheory.measureReal_nonneg
      (mul_nonneg (div_pos hε hR).le hp.le)).trans ?_
    rw [mul_right_comm, div_mul_cancel₀ ε hR.ne']
  · intro hot n x hx rev i
    exact (h.hit (fun _ => StateSpace.ctensor_cfamily) cj (Vec.Speed.atA.localized_shear mx l) K hot n x hx rev i).trans
      (mul_le_mul_of_nonneg_right hdm (ArchChart.gauge_nonneg ..))

#print axioms common_cost
end AbsoluteHodge.Bridge.K1
