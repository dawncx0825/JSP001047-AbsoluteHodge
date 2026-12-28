module
public import Bridge.ScreenPPPath
public import OAI.NumberTheory.Transcendence.PeriodBounds.FlagInterpolation.OrientationComparisonProofs
public import OAI.NumberTheory.Transcendence.PeriodBounds.Vec.SpeedProofs

/-! A path through the distinguished antidiagonal of an activation produces a marked grid with explicit speed. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.PP
open OAI.NumberTheory.Transcendence.PeriodBounds
open OAI.NumberTheory.Transcendence.Schanuel.MovingFlags
open StateSpace Filter LimitStates FlagInterpolation FullBand

open Grid
open scoped Alphabet Topology

variable [Digit] {Ω : Type} {B : Batch Ω} [B.VanishingBatch]
    {t : Therm} {K : LogScale B.U} {P : PairGauge}
    {N : ℕ} {speed : ℕ → ℝ} {W : Square B t}
attribute [local instance] FullBandLaws.holds FullBand.Nesting.holds Vec.Speed.holds Vec.MoreSpeed.holds

variable {b : Bond} {c : ℝ} {r : GridRateBounds}

theorem grid_from_path {a : Activation B} {bd : Therm → Bond}
    (ha : a.TracedActivation K bd) (ac : Across P B t r)
    (s : Signs P B K t) (hn : 1 ≤ N) (hw : 0 < t.width)
    (rank : RankTwo B P K) (cost : Conserves B P K)
    {x : ℤ → ComplexBandFamily B t Unit} (h : Grid.Path P K (a.N t) (a.P t) b c x) :
    ∃ W : Square B t, a.Mark W ∧ Built P K N (pathSpeed r c N) W ∧
      Grid.All K N (pathSpeed r c N) (PuiseuxBounds.tension t.width b (2*N+1)) W := by
  obtain ⟨W, e⟩ := PuiseuxBounds.exists_recurs true 1 x
  have ctr := (ha.diamond t hw).center
  obtain ⟨mark, g, all⟩ := path_core ha.trace ac s hn hw le_rfl h ctr e
  exact ⟨_, mark, grid_built ha.trace g s rank cost mark ctr, all⟩

end AbsoluteHodge.Bridge.PP
