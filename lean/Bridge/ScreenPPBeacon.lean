module
public import Bridge.ScreenPPHeat
public import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Mesh.Devices
public import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.SurfaceResults
public import Bridge.ScreenPPFlight
public import OAI.NumberTheory.Transcendence.PeriodBounds.CuspComparison.UniformVisibility
public import OAI.NumberTheory.Transcendence.PeriodBounds.LawsProofs

/-! Recover all three Maxwell states and their common tail and localization bounds from the seed. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.PP

open OAI.NumberTheory.Transcendence.PeriodBounds
open OAI.NumberTheory.Transcendence.Schanuel.MovingFlags
open StateSpace Filter _root_.Topology LimitStates CuspComparison FullBand
open scoped Alphabet

attribute [local instance] FullBandLaws.holds StepMotion.holds ShearOne.of_prerequisites

variable [Digit] {Ω : Type} {B : Batch Ω} [B.VanishingBatch] {t : Therm}
    {K : LogScale B.U} {a : Activation B} {m : ∀ i, Meter (B.arena i)}

lemma flare (tr : B.Trace K) (s : AsymptoticMeasurements B.U K.height m)
    (h : a.PhaseSeeds K m) (ht : 0 < t.width) :
    (∀ i, (a.red t i).RMaxwell) ∧ (∀ i, (a.plus t i).Maxwell) ∧ (∀ i, (a.minus t i).Maxwell) ∧
    Activation.MaxwellEstimates K (CuspComparison.bound t) (a.red t) ∧
    Activation.MaxwellEstimates K (CuspComparison.bound t) (a.plus t) ∧
    Activation.MaxwellEstimates K (CuspComparison.bound t) (a.minus t) := by
  have b : Radius t (CuspComparison.bound t) := Classical.epsilon_spec (radiance.bounds t)
  obtain ⟨v,hv,r⟩ := h.red t ht
  obtain ⟨w,hw,p⟩ := h.plus t ht
  obtain ⟨_,red,_⟩ := (radiance.applies s t).real hv
  obtain ⟨_,plus,minus,_⟩ := (radiance.applies s t).complex hw
  have rvis i := b.real (tr.one_lt i).le (hv.heats i)
  have pvis i := b.pair (tr.one_lt i).le (hw.heats i)
  unfold Activation.minus
  rw [r,p]
  refine ⟨red, plus, minus, ⟨fun i => (rvis i).1,fun i => (rvis i).2⟩,
    ⟨fun i => (pvis i).1,fun i => (pvis i).2⟩, ⟨?_,?_⟩⟩
  · intro i
    change (complexMaxwell t (w i)).conj.Close _ _
    rw [reflect (plus i)]
    exact (pvis i).1.reindex _
  · intro i
    change (complexMaxwell t (w i)).conj.Tails _ _ _
    rw [reflect (plus i)]
    exact (pvis i).2.reindex _

end AbsoluteHodge.Bridge.PP
