module
public import Bridge.HodgeBand

/-! Use less than half the affordable packet precision. The loss from
rounding the logarithmic depth is absorbed in the index estimate. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.RankTest
open Matrix Filter Isolate OrbitFrame Disk
open OAI.NumberTheory.Transcendence MumfordTate.Spec Schanuel.MovingFlags
open PeriodBounds PeriodBounds.MarkedSystems PeriodBounds.FlagInterpolation
open PeriodBounds.SchwarzBounds PeriodBounds.LimitStates PeriodBounds.DigitWindows
open PeriodBounds.HodgeBounds PeriodBounds.ArithmeticOrbits PeriodBounds.ReturnBounds
open scoped Alphabet Topology
attribute [local instance] binary arena_laws
set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 170000
local notation "Z₂" => ℤ_[2]
local notation "Key" => InsertionMatch.Key
variable {I : Type} [Fintype I] [DecidableEq I] {W : Hall}
    {S : Scale ℕ} {K : LogScale S.U} {N : ℕ} {H : ℕ → Region} [S.Brief H]

variable {ε : ℝ}
def cutDepth (ε : ℝ) (k : ℝ) := depth (ε/3) k

theorem cut_price (k : Stage) (he : 0 < ε) :
    ∀ᶠ j in atTop, k.k j ^ (ε/6) ≤ (2:ℝ)^cutDepth ε (k.k j) := by
  have two : (1:ℝ) < 2 := by norm_num
  have grow : Tendsto (fun j => Real.logb 2 (k.k j)) atTop atTop :=
    (Real.tendsto_log_atTop.comp k.grows).atTop_div_const (Real.log_pos two)
  filter_upwards [grow.eventually (eventually_ge_atTop (6 / ε))] with j hj
  have hp : 0 < k.k j := lt_of_lt_of_le (by norm_num) (k.two j)
  have round := Nat.lt_floor_add_one (ε/3 * Real.logb 2 (k.k j))
  have hh := (div_le_iff₀ he).mp hj
  have le : Real.logb 2 (k.k j) * (ε/6) ≤ (cutDepth ε (k.k j) : ℝ) := by
    unfold cutDepth depth
    nlinarith
  have h := Real.rpow_le_rpow_of_exponent_le two.le le
  rwa [Real.rpow_mul (by norm_num : (0:ℝ) ≤ 2), Real.rpow_logb (by norm_num) two.ne' hp,
    Real.rpow_natCast] at h

theorem cut_digit (tr : S.Trace K) (he : 0 < ε) :
    S.AtDigit (fun j => (cutDepth ε (K.height j) : ℤ)) (ε/3) := by
  have e (j) : (cutDepth ε (K.height j) : ℤ) = Digit.place K (ε/3) j := by
    have h := mul_nonneg (by positivity : 0 ≤ ε/3) (Real.logb_nonneg (by norm_num : (1:ℝ) < 2)
      (tr.one_lt j).le)
    rw [cutDepth,depth,Int.natCast_floor_eq_floor h,Real.logb,← mul_div_assoc]
    rfl
  simp_rw [e]
  exact tr.place_at _

theorem depth_room (tr : S.Trace K) (he : 0 < ε) :
    ∀ᶠ j in S.U, (middle (cutDepth ε ∘ K.height) j).len ≤ depth ε (K.height j) :=
  depth_ge_len tr (three_boxes (cut_digit tr he)).1 (by linarith)

#print axioms cut_price
#print axioms depth_room
end AbsoluteHodge.Bridge.RankTest
