module
public import Bridge.SeedDefect
public import Bridge.IsolateCertTable
public import OAI.NumberTheory.Transcendence.PeriodBounds.ArithmeticOrbits.WeakOrbit

/-! Effective comparison gives orbit certificates on the specific
components chosen by the return argument. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge
open Filter Matrix OAI.NumberTheory.Transcendence
open PeriodBounds PeriodBounds.ReturnBounds PeriodBounds.MarkedSystems
open PeriodBounds.ArithmeticOrbits PeriodBounds.SchwarzBounds
attribute [local instance] binary
variable {W : Hall} {σ ι : Type} [Fintype σ] [Fintype ι] {g : ι → W.A}
    {idx : σ → ι} {c : ℕ → Couple W g idx} {k : Stage} {γ α : ℝ}
    {I : Type} [Fintype I] [DecidableEq I]

set_option maxHeartbeats 1200000 in
theorem orbit_coarse (ho : FullOrbitBound) [Arena.Facts]
    (Y : Screen W I) (hY : FullComparisonData Y) (h : Trail c k γ α) :
    LinkedOrbitBounds k.k (fun n => arithmetic Y.ρ (c n).pass) :=
  ho Y hY (fun n => coarse_slip (c n).toPair) k.k (slow_coarse h)

end AbsoluteHodge.Bridge
