module
public import Bridge.ScreenPPProbes
public import OAI.NumberTheory.Transcendence.PeriodBounds.SweepEstimates.ClampedSpeeds

/-! Bound the distance between lifted columns by their initial distance and the costs of the two vertical edges. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.PP

open OAI.NumberTheory.Transcendence.PeriodBounds
open OAI.NumberTheory.Transcendence.Schanuel.MovingFlags
open LimitStates Filter SweepEstimates
open scoped Kinetic Topology ENNReal

attribute [local instance] FullBandLaws.holds

variable [Digit] {Ω : Type} {B : Batch Ω} [B.VanishingBatch] {K : LogScale B.U}
    {x y u v x' y' u' v' : ComplexBandFamily B Therm.unit Unit} {P : PairGauge}

def ColumnTrial (P : PairGauge) (K : LogScale B.U)
    (x y u v x' y' u' v' : ComplexBandFamily B Therm.unit Unit) : Prop :=
  ∀ i, RowComparison P (K.height i) SweepEstimates.error
    (x i, y i) (u i, v i) (x' i, y' i) (u' i, v' i)

lemma column_defect (tr : B.Trace K)
    (hx : x.Good) (hy : y.Good) (hu : u.Good) (hv : v.Good)
    (hx' : x'.Good) (hy' : y'.Good) (hu' : u'.Good) (hv' : v'.Good)
    (e : ColumnTrial P K x y u v x' y' u' v') {s : ℝ} (hs : 0 ≤ s) :
    x'.obj.Dshift s u'.obj + y'.obj.Dshift s v'.obj ≤
      x.obj.Dshift s u.obj + y.obj.Dshift s v.obj := by
  rw [← hx'.shows.Dshift hu'.shows hs, ← hy'.shows.Dshift hv'.shows hs,
    ← hx.shows.Dshift hu.shows hs, ← hy.shows.Dshift hv.shows hs]
  have z : B.eval (fun _ => SweepEstimates.error) = 0 := by
    rw [B.eval_eq_zero_iff]
    simpa only [zero_mul] using tr.weight_tendsto.mul_const SweepEstimates.error
  unfold BandFamily.Dshift
  rw [← B.eval_add, ← B.eval_add]
  have h (i) := (e i).defect hs
  refine le_trans (b := B.eval (fun i => ((x i).Ds s (u i)).toReal + ((y i).Ds s (v i)).toReal
      + SweepEstimates.error)) (B.eval_mono ?_) ?_
  · filter_upwards [hx.localized, hy.localized, hu.localized, hv.localized,
      hx'.localized, hy'.localized, hu'.localized, hv'.localized] with i a b c d a' b' c' d'
    have f := StateSpace.Ds_lt_top hs a c
    have g := StateSpace.Ds_lt_top hs b d
    have m := ENNReal.toReal_mono (by simp [f.ne, g.ne]) (h i)
    simp only [ENNReal.toReal_add (StateSpace.Ds_lt_top hs a' c').ne
      (StateSpace.Ds_lt_top hs b' d').ne, ENNReal.toReal_add (ENNReal.add_ne_top.mpr ⟨f.ne,g.ne⟩)
      ENNReal.ofReal_ne_top, ENNReal.toReal_add f.ne g.ne,
      ENNReal.toReal_ofReal (by norm_num [SweepEstimates.error] : 0 ≤ SweepEstimates.error)] at m
    exact m
  · rw [B.eval_add, z, add_zero]

variable [Kinetic] [∀ i, (B.arena i).Spry]

lemma column_cost (tr : B.Trace K) (hp : Vec.Matches P)
    (e : ColumnTrial P K x y u v x' y' u' v')
    (h : P.LowCost K x u) (g : P.LowCost K y v) :
    P.LowCost K x' u' ∧ P.LowCost K y' v' := by
  unfold PairGauge.LowCost at *
  have z : Tendsto (fun i => K.height i / Real.log (K.height i) *
      (SweepEstimates.error / K.height i)) B.U (𝓝 0) := by
    have a := tr.weight_tendsto.mul_const SweepEstimates.error
    rw [zero_mul] at a
    refine a.congr fun i => ?_
    rw [tr.weight]
    have := tr.pos i
    field_simp
  have b := (h.add g).add z
  rw [add_zero, add_zero] at b
  have cost (i) : P.H (x' i) (u' i) + P.H (y' i) (v' i) ≤
      P.H (x i) (u i) + P.H (y i) (v i) + SweepEstimates.error / K.height i := (e i).cost
  have nn (i) : 0 ≤ K.height i / Real.log (K.height i) :=
    div_nonneg (tr.pos i).le (tr.log_pos i).le
  have left (i) : 0 ≤ P.H (x' i) (u' i) := (Vec.Meter.atA hp).nonneg (e i).orbit1
  have right (i) : 0 ≤ P.H (y' i) (v' i) := (Vec.Meter.atA hp).nonneg (e i).orbit2
  constructor
  · refine squeeze_zero (fun i => mul_nonneg (nn i) (left i)) ?_ b
    intro i
    rw [← mul_add, ← mul_add]
    exact mul_le_mul_of_nonneg_left ((le_add_of_nonneg_right (right i)).trans (cost i)) (nn i)
  · refine squeeze_zero (fun i => mul_nonneg (nn i) (right i)) ?_ b
    intro i
    rw [← mul_add, ← mul_add]
    exact mul_le_mul_of_nonneg_left ((le_add_of_nonneg_left (left i)).trans (cost i)) (nn i)

end AbsoluteHodge.Bridge.PP
