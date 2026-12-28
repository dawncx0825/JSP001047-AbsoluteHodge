module
public import OAI.NumberTheory.Transcendence.PeriodBounds.CuspComparison.UniformSeeds
public import OAI.NumberTheory.Transcendence.PeriodBounds.CuspComparison.ThetaActivation
public import OAI.NumberTheory.Transcendence.PeriodBounds.GateCosts.PhaseMeter

/-! Select one family of seeds for all admissible meters. Apply the actual phase meter on a thermal sequence. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.PP

open OAI.NumberTheory.Transcendence.PeriodBounds
open OAI.NumberTheory.Transcendence.Schanuel.MovingFlags
open Filter LimitStates CuspComparison

theorem shared_seed [Beacons] [Digit] {Ω : Type} (B : Batch Ω) [B.VanishingBatch]
    (K : LogScale B.U) (large : ∀ i, 1 ≤ K.height i) :
    ∃ a : Activation B, ∀ {m}, AsymptoticMeasurements B.U K.height m → a.PhaseSeeds K m := by
  choose v hv using fun t => Beacons.soak B.arena K.height large t reQ
  choose w hw using fun t => Beacons.soak B.arena K.height large t plusQ
  let a : Activation B :=
    ⟨fun t i => StateSpace.glow t (v t i), fun t i => StateSpace.complexMaxwell t (w t i)⟩
  refine ⟨a,?_⟩
  intro m s
  exact ⟨fun t _ => ⟨v t, hv t s, rfl⟩, fun t _ => ⟨w t, hw t s, rfl⟩⟩

theorem thermal_seed [Beacons] [GateCosts.PhaseCostControl] : ThetaInputLaws where
  ignites W := by
    let m (i) : Meter (W.B.arena i) := GateCosts.glass (W.fuel i)
    obtain ⟨t,_,e⟩ := GateCosts.PhaseCostControl.ready
    have s : AsymptoticMeasurements W.B.U W.K.height m :=
      ⟨W.grows,t,fun i => e (W.fuel i)⟩
    obtain ⟨a,h⟩ := shared_seed W.B W.K (fun i => (W.trace.one_lt i).le)
    exact ⟨a,W.trace,m,s,h s⟩

end AbsoluteHodge.Bridge.PP
