module
public import Bridge.K1Serve
public import Bridge.K1HeightVenue

/-! Reduce packet supply to the physical tests at the slots. Parameters with a uniform fee can be chosen before choosing a packet field. -/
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

def SlotBudget (gr : Grids free big G) (E : ArchCharts V) (hi : ℝ)
    (Q : Post.Scope S.U (Choices a U)) (T : Tent V) (α J τ : ℝ) (M D : ℕ)
    (d : Desc a i) (plan : Plan (a i).SectorChart f.N) : Prop :=
  ∃ (W : Bool → ℝ) (η : ℝ), ModeEstimates.Fit hgt η W D ∧ W true = hgt ^ d.β ∧
    ∀ q : ArithmeticGates T (windings plan), q.e = bandRoot V hgt (seatCount V f.N) →
      q.HodgeEstimate (windEncore T I) hgt (seatCount V f.N) M (allowance k a α i) ∅ →
      ∀ F : PacketField (a i).leaf, ∀ r : q.Receipt F.φ M (allowance k a α i),
        SlotTest gr E hi Q q W η J τ (F := F) r

def PhysicalSlots (gr : Grids free big G) (E : ArchCharts V) (hi α : ℝ) (T : Tent V) : Prop :=
  ∀ f : HodgeBounds.Format, f.Valid α →
  ∀ᶠ M in atTop, ∃ᶠ J : ℝ in atTop, ∀ τ : ℝ, 0 < τ →
    ∃ (D : ℕ) (Q : Post.Scope S.U (Choices a U)), ∀ᶠ i in S.U,
      Engagement T (a i) → Service T (a i) (k.height i) (seatCount V f.N) M (allowance k a α i) ∅ →
      ∀ d : Desc a i, d.Fits f (k.height i) →
      ∀ plan : Plan (a i).SectorChart f.N, Ready (k.height i) d.plate plan →
        SlotBudget gr E hi Q T α J τ M D d plan

lemma pool_cut (k : LogScale S.U) (T : Tent V) (v : f.Valid α) :
    ∀ᶠ i in S.U, ∀ β ∈ Set.Icc f.βlo f.βhi, T.safeStart ≤ (k.height i) ^ β := by
  have grow := (tendsto_rpow_atTop (show 0 < f.βlo by linarith [v.lo])).comp k.grows
  filter_upwards [grow.eventually (eventually_ge_atTop T.safeStart),
    k.grows.eventually (eventually_ge_atTop 1)] with i bound hi β hb
  exact le_trans bound (Real.rpow_le_rpow_of_exponent_le hi hb.1)

set_option maxHeartbeats 1000000 in
theorem budget_packet {gr : Grids free big G} {E : ArchCharts V}
    (active : Engagement T (a i))
    (serve : Service T (a i) hgt (seatCount V f.N) M (allowance k a α i) ∅)
    (ready : Ready hgt d.plate plan) (hs : T.safeStart ≤ hgt ^ d.β)
    (hn : ModeEstimates.fee T D M ≤ N) (budget : SlotBudget gr E hi Q T α J τ M D d plan) :
    CastPacket gr E hi Q d plan N α (ModeEstimates.fee T D M) J τ := by
  obtain ⟨W,η,fit,eq,test⟩ := budget
  have start : T.safeStart ≤ W true := eq.symm ▸ hs
  have pool : ModeEstimates.Pool T W :=
    .of_ge (fun j => by cases j; exact start.trans fit.order; exact start)
  refine service_packet serve ready.plan active.tuned pool.s
    (pool.w.trans (T.c_lt.trans T.c'_rw)) fit pool.toDepth eq hn ?_ test
  rw [eq,allowance,mul_div_assoc',mul_comm (hgt ^ α),← mul_assoc]

set_option maxHeartbeats 1100000 in
theorem supply_of_slots [T2Space V.T] [Finite I] [Nonempty I]
    {gr : Grids free big G} {E : ArchCharts V}
    (env : KEnv k a E R α)
    (tests : ∀ T : Tent V, T.g.Minted → T.normalize = true →
      (∀ᶠ i in S.U, Engagement T (a i)) → PhysicalSlots gr E hi α T) :
    CastSupply gr E hi α := by
  obtain ⟨T,minted,norm,active,run⟩ := height_venue env.spread env.pulse
  intro f v
  obtain ⟨M,service,orders⟩ := ((run (seatCount V f.N)).and (tests T minted norm active f v)).exists
  refine orders.mono fun J hJ τ pos => ?_
  obtain ⟨D,Q,slots⟩ := hJ τ pos
  apply Eventually.frequently
  filter_upwards [eventually_ge_atTop (ModeEstimates.fee T D M)] with N hn
  refine ⟨ModeEstimates.fee T D M,Q,by exact_mod_cast ModeEstimates.fee_pos T D M,?_⟩
  filter_upwards [active,service,slots,pool_cut k T v] with i hi hs test pool
  intro d fits plan ready
  exact budget_packet hi hs ready (pool _ fits.β) hn (test hi hs d fits plan ready)

end AbsoluteHodge.Bridge.K1
