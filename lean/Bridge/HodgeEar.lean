module
public import Bridge.HodgeAssembly
public import Bridge.K1Norm

/-! Identify actual packet measurements with the survey windows of
the arithmetic specialization statement. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.RankTest
open Filter PP K1
open OAI.NumberTheory.Transcendence PeriodBounds HodgeBounds
open Schanuel.MovingFlags LimitStates DiagramBounds
attribute [local instance] OriginalSpaceLaws.holds FullBand.Core.holds Arena.Facts.holds
  StateSpace.CoreLaw.holds
set_option maxHeartbeats 1450000
set_option synthInstance.maxHeartbeats 190000

variable [Digit] {V : Chapel} {Z : Type} {a : ℕ → Hour V Z} {U : Ultrafilter ℕ}
    {N : ℕ} {hi α : ℝ} {E : ArchCharts V}

private theorem ear_aux {u : Ultrafilter ℕ} {k : LogScale u}
    (free : (U : Filter ℕ) ≤ atTop) (big : ∀ i, 2 ≤ k.height i)
    (m : Choices a U) (z : Z) (hn : 1 ≤ N) (plays : ∀ j, (E j).Plays N)
    {A : ℕ → Arena} {p : ∀ i, (a i).Choice z}
    (W : Square ⟨asScale k,A⟩ Therm.front) (g : GridBounds k N W)
    (hp : p = fun i => (m i).pick z)
    (eq : A = ((standard_survey (S := asScale k) (k := k) free big m z).hearth big).B.arena) :
    seesEar (k := k) big Therm.front E m
      ⟨fun _ => z,p,A,fun i j => (E j).deposit W i⟩ := by
  subst A
  subst p
  let s := standard_survey (S := asScale k) (k := k) free big m z
  exact ⟨s,W,s.admissible big E hn plays W g,rfl⟩

variable {S : Scale ℕ} {k : LogScale S.U}
    {free : (U : Filter ℕ) ≤ atTop} {big : ∀ i, 2 ≤ k.height i}
    {G : Choices a U → ∀ j, ChartGrid a k N j}

theorem ear_of_seen (tr : S.Trace k) (gr : Grids free big G)
    (hn : 1 ≤ N) (plays : ∀ j, (E j).Plays N)
    {m : Choices a U} {v : EvaluationWindow a}
    (hv : Device.seen (ChartGrid.devices E G hi) m v) :
    seesEar (k := k) big Therm.front E m v := by
  obtain ⟨z,rfl⟩ := hv
  cases S with
  | mk u w hw =>
    change LogScale u at k
    have eq : w = (asScale k).weight :=
      funext fun i => (tr.weight i).trans ((trace_asScale k tr.large).weight i).symm
    change w = fun i => max 0 (Real.log (k.height i))⁻¹ at eq
    subst w
    exact ear_aux (k := k) free big m z hn plays (G m z).W
      (chart_bounds _ (gr m z).1) (gr m z).2.1 (gr m z).2.2

theorem framed_of_ears (tr : S.Trace k) (gr : Grids free big G)
    (hn : 1 ≤ N) (plays : ∀ j, (E j).Plays N)
    (f : Framed k Therm.front α (seesEar (k := k) big Therm.front E (a := a) (U := U))) :
    Framed k Therm.front α (Device.seen (ChartGrid.devices E G hi)) := by
  intro D _ c valid
  obtain ⟨h,m,t,agree⟩ := f c valid
  exact ⟨h,m,t,fun d _ _ v w => agree d (ear_of_seen tr gr hn plays v)
    (ear_of_seen tr gr hn plays w)⟩

#print axioms framed_of_ears
end AbsoluteHodge.Bridge.RankTest
