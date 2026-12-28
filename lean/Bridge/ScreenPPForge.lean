module
public import Bridge.ScreenPPFlight
public import Bridge.ScreenPPAcross
public import Bridge.ScreenPPKiln

/-! Produce a marked finite grid from the traced activation, theta estimate, rank-two bounds and sign criterion. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.PP

open OAI.NumberTheory.Transcendence.PeriodBounds
open OAI.NumberTheory.Transcendence.Schanuel.MovingFlags
open LimitStates Filter SweepEstimates Grid
open scoped Kinetic Compass Season Stoker Aura

attribute [local instance] FullBandLaws.holds

variable [Digit] {Ω : Type} {B : Batch Ω} [B.VanishingBatch]
    {t : Therm} {a : Activation B} {P : PairGauge}

variable [Aura] [Vec.Flat] [∀ i, (B.arena i).Spry]

theorem forge {K : LogScale B.U} {d : Therm → Bond} {N : ℕ}
    (hp : Vec.Matches P) (ha : a.TracedActivation K d)
    (r : SurfaceMetric.LevelThreeModel) (hh : a.Theta K r.p) (u : Inside t)
    (hn : 1 ≤ N) (rank : RankTwo B P K) (s : Signs P B K t) :
    ∃ (speed : ℕ → ℝ) (b : Bond) (W : Square B t),
      a.Mark W ∧ Built P K N speed W ∧ Grid.All K N speed b W := by
  obtain ⟨b,c,x,h⟩ := exists_path hp ha r hh u
  obtain ⟨_, ac⟩ := orbital_rates.across t.width
  have z := (conservation_holds (inferInstance : Compass)).conserves hp B ha.trace
  obtain ⟨W,m,q,l⟩ := grid_from_path ha (ac B hp le_rfl) s hn u.width rank z h
  exact ⟨_,_,W,m,q,l⟩

end AbsoluteHodge.Bridge.PP
