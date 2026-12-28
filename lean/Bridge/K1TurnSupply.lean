module
public import Bridge.K1Turns

/-! A single choice of the phase and an annular lower bound suffice.
Radial measurements and displacement at zero use the same packet
prices and the same charge scale as the physical test. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.K1
open OAI.NumberTheory.Transcendence PeriodBounds HodgeBounds FourierGates Filter Topology
open Schanuel.ShiftedLattice Schanuel.Presentation Schanuel.MovingFlags VolumeComparison PriceSelection
open HodgeBounds.DiagramBounds Seating Arena SeedCompilation PP LimitStates
open OAI.Analysis.Harmonic MeasureTheory
open scoped Alphabet

attribute [local instance] OriginalSpaceLaws.holds FullBand.Core.holds Arena.Facts.holds
  StateSpace.CoreLaw.holds FieldComparison.CentroidCosts.holds GlobalRecentering.holds
variable [Digit] {I : Type} {U : Ultrafilter ℕ} {V : Chapel} {a : ℕ → Hour V I}
    {S : Scale ℕ} {k : LogScale S.U} {N n R : ℕ} {f : HodgeBounds.Format}
    {i : ℕ} {d : Desc a i} {p : Probe d.Y}
    {plan : Plan (a i).SectorChart f.N} {v : Invoice V.RankI f.N}
    {s : SeedCompilation.Stage} {room : SeedCompilation.Room}
    {α H δ B τ A J hi : ℝ}
    {free : (U : Filter ℕ) ≤ atTop} {big : ∀ i, 2 ≤ k.height i}
    {G : Choices a U → ∀ j, ChartGrid a k R j}

local notation "hgt" => k.height i
local notation "t" => Therm.front

open CompositeHeights

variable {T : Tent V} {Q : Post.Scope S.U (Choices a U)}
    {q : ArithmeticGates T (windings plan)} {η : ℝ} {W : Bool → ℝ}
    {M D : ℕ} {X : ℝ}

def TurnBudget (gr : Grids free big G) (E : ArchCharts V) (hi : ℝ)
    (Q : Post.Scope S.U (Choices a U)) (T : Tent V) (α J τ : ℝ) (M D : ℕ)
    (d : Desc a i) (plan : Plan (a i).SectorChart f.N) : Prop :=
  ∃ (W : Bool → ℝ) (η : ℝ), ModeEstimates.Fit hgt η W D ∧ W true = hgt ^ d.β ∧
    ModeEstimates.fee T D M * η ≤ tolerance (panelAmp V.RankI f.N J Therm.front.width) (τ^2 / 33) ∧
    ∀ q : ArithmeticGates T (windings plan), q.e = bandRoot V hgt (seatCount V f.N) →
      q.HodgeEstimate (windEncore T I) hgt (seatCount V f.N) M (allowance k a α i) ∅ →
      ∀ F : PacketField (a i).leaf, ∀ r : q.Receipt F.φ M (allowance k a α i),
        TurnTest gr E hi Q q W η J τ (F := F) r

def PhysicalTurns (gr : Grids free big G) (E : ArchCharts V) (hi α : ℝ) (T : Tent V) : Prop :=
  ∀ f : HodgeBounds.Format, f.Valid α →
  ∀ᶠ M in atTop, ∃ᶠ J : ℝ in atTop, ∀ τ : ℝ, 0 < τ →
    ∃ (D : ℕ) (Q : Post.Scope S.U (Choices a U)), ∀ᶠ i in S.U,
      Engagement T (a i) → Service T (a i) (k.height i) (seatCount V f.N) M (allowance k a α i) ∅ →
      ∀ d : Desc a i, d.Fits f (k.height i) →
      ∀ plan : Plan (a i).SectorChart f.N, Ready (k.height i) d.plate plan →
        TurnBudget gr E hi Q T α J τ M D d plan


set_option maxHeartbeats 1300000 in
theorem supply_of_turns [T2Space V.T] [Finite I] [Nonempty I]
    {gr : Grids free big G} {E : ArchCharts V}
    (chosen : Digit.val = 2 ∨ Digit.val = 5) (trace : S.Trace k)
    (env : KEnv k a E R α)
    (tests : ∀ T : Tent V, T.g.Minted → T.normalize = true →
      (∀ᶠ i in S.U, Engagement T (a i)) → PhysicalTurns gr E hi α T) :
    CastSupply gr E hi α := by
  refine supply_of_slots env (fun T minted norm active f v => ?_)
  filter_upwards [tests T minted norm active f v] with M hm
  refine (hm.and_eventually (eventually_ge_atTop 0)).mono fun J h τ pos => ?_
  obtain ⟨D,Q,turn⟩ := h.1 τ pos
  obtain ⟨ε,ep,tiny⟩ := arc_tolerance (V := V) (f := f) (J := J) pos
  let R' := radial_scope chosen trace gr E env.plays T hi v ep
  refine ⟨D,Q.both R',?_⟩
  filter_upwards [turn,pool_cut k T v] with i trial cut act serv d fits plan ready
  obtain ⟨W,η,fit,eq,fee,test⟩ := trial act serv d fits plan ready
  have start : T.safeStart ≤ W true := eq.symm ▸ cut _ fits.β
  have pool : ModeEstimates.Pool T W :=
    .of_ge (fun j => by cases j; exact start.trans fit.order; exact start)
  refine ⟨W,η,fit,eq,fun q root est F r => ?_⟩
  exact slot_of_turns (F := F) r h.2 pos tiny serv.stage.toAdmissibleStage act ready.plan
    fit pool.toDepth pool.s (pool.w.trans (T.c_lt.trans T.c'_rw)) fee
    (test q root est F r) (fun _ h => h)

end AbsoluteHodge.Bridge.K1
