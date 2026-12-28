module
public import Bridge.K1Profile
public import Bridge.K1Scalar
public import Bridge.K1Grid
import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.ComplexResults

/-! Hodge norm estimate, specialized to the actual packet grids. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.K1
open OAI.NumberTheory.Transcendence PeriodBounds HodgeBounds
open LimitStates Filter Schanuel.MovingFlags PP FullBand

theorem norm_estimate : HodgeNormEstimate := @norm_of_scalar Dipole.scalar_test

attribute [local instance] OriginalSpaceLaws.holds FullBand.Core.holds Arena.Facts.holds
  StateSpace.CoreLaw.holds StateSpace.TensorFacts.holds FullBandLaws.holds

variable [Digit] {V : Chapel} {I : Type} {a : ℕ → Hour V I} {U : Ultrafilter ℕ}
    {S : Scale ℕ} {k : LogScale S.U} {N : ℕ} {j : I}
    {free : (U : Filter ℕ) ≤ atTop} {big : ∀ i, 2 ≤ k.height i}
    {G : Choices a U → ∀ j, ChartGrid a k N j}

private lemma bounds_aux {B : Batch ℕ} [B.VanishingBatch]
    {t : Therm} {W : Square B t} {P : PairGauge}
    {R : LogScale B.U} {σ : ℕ → ℝ}
    (core : Grid.Core P R N σ W) (mark : W.node (0,0) = B.MC t)
    (g : P = Vec.gauge) : GridBounds R N W := by
  subst P
  exact ⟨⟨σ,core⟩,mark.symm ▸ B.step_mc t⟩

lemma chart_bounds (Z : ChartGrid a k N j) (g : Z.gauge = Vec.gauge) :
    GridBounds k N Z.W := by
  exact @bounds_aux _ N _ Z.van _ _ _ _ _ Z.grid.toCore Z.mark.marker_eq g

private lemma grid_profile (T : ThermalSequence ℕ)
    {N : ℕ} {A : ℕ → Arena}
    (W : Square ⟨asScale T.K,A⟩ Therm.front) (eq : A = T.B.arena)
    (grid : GridBounds T.K N W)
    (E : ArchCharts V) (plays : ∀ j, (E j).Plays N) (j : V.J) :
    ProfileBounds T.K Therm.front ((E j).deposit W) := by
  subst A
  exact (norm_estimate T grid (V.f j).punctured (plays j)).2

set_option maxHeartbeats 720000 in
theorem survey_profile
    (chosen : Digit.val = 2 ∨ Digit.val = 5) (trace : S.Trace k)
    (gr : Grids free big G) (E : ArchCharts V) (plays : ∀ j, (E j).Plays N)
    (m : Choices a U) (z : I) (j : V.J) :
    ProfileBounds k Therm.front ((E j).deposit (G m z).W) := by
  cases S with
  | mk u w hw =>
    change LogScale u at k
    have eq : w = (asScale k).weight :=
      funext fun i => (trace.weight i).trans ((trace_asScale k big).weight i).symm
    change w = fun i => max 0 (Real.log (k.height i))⁻¹ at eq
    subst w
    let T := thermal_survey chosen big (standard_survey (S := asScale k) (k := k) free big m z)
    intro d hd
    exact grid_profile T (G m z).W (gr m z).2.2 (chart_bounds (G m z) (gr m z).1) E plays j hd

end AbsoluteHodge.Bridge.K1
