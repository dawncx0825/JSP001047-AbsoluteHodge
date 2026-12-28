module
public import Bridge.GridProfiles
public import Bridge.ScreenPPLamp
public import Bridge.K1Selection
public import Bridge.Stock
public import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.CoreProofs

/-! With the actual chart deposits there is no separate profile assumption.
Activation gives a grid with simultaneous flags and a positive tariff. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.PP
open OAI.NumberTheory.Transcendence PeriodBounds HodgeBounds SchwarzBounds
open Schanuel.MovingFlags Filter LimitStates CuspComparison FullBand

attribute [local instance] Arena.Facts.holds StateSpace.CoreLaw.holds
variable [Digit] [FullBand.Core] {V : Chapel} {Z : Type} {z : Z}
    {S : Scale ℕ} {k : LogScale S.U} {N : ℕ} {hi : ℝ} {d : ℕ → Hour V Z}

structure ChartGrid (d : ℕ → Hour V Z) (k : LogScale S.U) (N : ℕ) (z : Z) where
  arch : ℕ → Arena
  pick : ∀ i, (d i).Choice z
  W : Square ⟨S,arch⟩ Therm.front
  [van : Batch.VanishingBatch ⟨S,arch⟩]
  [spry : ∀ i, (arch i).Spry]
  gauge : PairGauge
  speed : ℕ → ℝ
  grid : Grid.Built gauge k N speed W
  a : Activation ⟨S,arch⟩
  seed : a.ActivatedSeed k
  mark : a.Mark W

attribute [instance] ChartGrid.van ChartGrid.spry

namespace ChartGrid
variable (G : ChartGrid d k N z) (E : ArchCharts V)

def device (hi : ℝ) : Device d k N hi z :=
  Device.of_built G.arch G.pick
    (fun i j r x => (E j).deposit G.W i r x) G.W G.grid G.seed G.mark

theorem profile (tr : S.Trace k) (plays : ∀ j, (E j).Plays N) :
    Profiled k Therm.front (G.device E hi).view := by
  have hv := G.van
  have hs := G.spry
  have good := fun j => cp_good (B := ⟨S,G.arch⟩) (plays j) G.grid.toCore
  cases S with
  | mk U w hw =>
    change LogScale U at k
    have eq : w = (asScale k).weight :=
      funext fun i => (tr.weight i).trans ((trace_asScale k tr.large).weight i).symm
    change w = fun i => max 0 (Real.log (k.height i))⁻¹ at eq
    subst w
    refine ⟨⟨G.van⟩,fun j => ⟨(E j).cp G.W,?_,fun _ _ _ => rfl⟩⟩
    exact good j

end ChartGrid
end AbsoluteHodge.Bridge.PP

