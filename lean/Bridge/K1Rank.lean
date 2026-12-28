module
public import Bridge.K1Signs
public import OAI.NumberTheory.Transcendence.PeriodBounds.Arena.CalculusProofs
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.RankTwoProof
public import OAI.NumberTheory.Transcendence.PeriodBounds.Vec.Helm.CayleyMonodromyProofs
public import OAI.NumberTheory.Transcendence.PeriodBounds.OriginalSpacesProofs
public import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.CoreProofs
public import OAI.NumberTheory.Transcendence.PeriodBounds.DiagramBounds.ArithmeticSpecialization

/-! Rank-two transport on the actual thermal sequence determined by
the packet choices, their prices and the selected embeddings. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.K1
open OAI.NumberTheory.Transcendence PeriodBounds Vec SurfaceMetric HodgeBounds
open ShearCalibration LimitStates Filter Schanuel.MovingFlags

attribute [local instance] OriginalSpaceLaws.holds FullBand.Core.holds Arena.Facts.holds
  StateSpace.CoreLaw.holds
variable [Digit] {α I : Type} {V : Chapel} {u : Ultrafilter α} {U : Ultrafilter ℕ}
    {k : LogScale u} {a : α → Hour V I} {m : Ministry a U}

def thermal_survey (chosen : Digit.val = 2 ∨ Digit.val = 5)
    (big : ∀ i, 2 ≤ k.height i) (s : Survey k m) : ThermalSequence α where
  chosen := chosen
  U := u
  fuel i := ((s.hearth big).candle i).fuel
  large := big
  grows := k.grows
  policy := (s.hearth big).policy
  matchedTemperature := (s.hearth big).matchedTemperature
  flagTemplateLaws := (s.hearth big).flagTemplateLaws

theorem rank_two [ArenaPricing] [Expo.FinitePricing] [CoverDepthLaw] [Meter] [Mission]
    [StateSpace.TensorFacts] [StateCosts] [Keel] [Hull] [Rudder]
    (est : RankTwoEstimate) (chosen : Digit.val = 2 ∨ Digit.val = 5)
    (big : ∀ i, 2 ≤ k.height i) (s : Survey k m) {P : PairGauge}
    (hp : Vec.Matches P) : Grid.RankTwo (s.hearth big).B P k :=
  RankTwoMonodromy.GridTransport.of_prerequisites est Helm.Four.holds
    (thermal_survey chosen big s) hp
end AbsoluteHodge.Bridge.K1
