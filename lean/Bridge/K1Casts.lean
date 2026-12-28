module
public import Bridge.K1Physical
public import Bridge.K1SlotBounds

/-! The remaining geometric comparisons at a slot are the two endpoint
estimates and a lower bound on the mean squared diagonal. In particular,
the cost estimate on the phase mesh is not an extra assumption. -/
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

def CastControl {F : ThermalInput} [F.Policy] [Fact (FlagTests.FlagTemplateLaws F.C)]
    {r : F.SynchronizedShift F.A} (s : Study r) (A h : ℝ) : Prop :=
  (∀ θ, ∀ᶠ b in r.season.L, s.Steady (tolerance A h) b θ) ∧
    (∀ᶠ n in atTop, ∀ x, 2 * (s.amp n)^2 ≤
      (∫ w, s.diag n (pair x w)^2 ∂circleMeasure) + h)

def Casts {F : PacketField (a i).leaf} {P : ExactCosts.Prices F.K}
    (gr : Grids free big G) (E : ArchCharts V) (hi : ℝ)
    (q : Post.Scope S.U (Choices a U))
    (ℓ : PrescribedBranch F.K) (M : ℕ → Reg ℕ)
    (g : ∀ z, (counter hgt M z).GateEvaluation (plan.inputsOf V.RankI) (Fleet Bool F.K))
    (book : Book P U) (pick : ∀ j, Pick (a i).leaf j)
    (N : ℕ) (J τ : ℝ) : Prop :=
  let c : PacketChoices (a i).leaf U := ⟨F,P,book,pick⟩
  let wick := Wick.simple (one_le_two.trans (big i)) free
  ∀ (m : Choices a U) (hm : m i = c) (j : I), q.good i m →
    let b := site c j wick (big i)
    letI := ThermalInput.regular b.fuel
    letI : Fact (FlagTests.FlagTemplateLaws b.fuel.C) := ⟨c.book.fuel_league wick (c.σ j)⟩
    let song := moved (a := a) (i := i) (gr.chamber_eq E m hm j hi)
      ((ChartGrid.devices E G hi m j).view.sings t k.height f.C i)
    ∃ (angle : Spin → ℝ) (basic : ℕ → ∀ X : Reg ℕ, Fleet Bool F.K X → Prop),
      (∀ n z, basic n _ (g n z)) ∧
      (∀ ε : ℝ, 0 < ε → ∃ ρ > (0 : ℝ), ∀ z,
        Jet.Reverb N ε ρ (signal hgt z) ℓ (c.σ j) b.pod (basic z)) ∧
      (∀ᶠ z in atTop, ∀ᶠ m in atTop, ∀ x, ℓ.Sturdy (c.σ j)
        (VolumeComparison.tick m) (N * signal hgt z) (g z x m)) ∧
      (∀ z, CastControl
        (slotStudy ℓ (c.σ j) g b.fuel.ink (fun θ => song (swirl (ℓ.S true) θ) (angle θ)) J Therm.front.width z)
        (panelAmp V.RankI f.N J Therm.front.width) (τ^2/33))

set_option maxHeartbeats 840000 in
theorem physical_of_casts {F : PacketField (a i).leaf} {P : ExactCosts.Prices F.K}
    {gr : Grids free big G} {E : ArchCharts V} {q : Post.Scope S.U (Choices a U)}
    {ℓ : PrescribedBranch F.K} {M : ℕ → Reg ℕ}
    {g : ∀ z, (counter hgt M z).GateEvaluation (plan.inputsOf V.RankI) (Fleet Bool F.K)}
    {book : Book P U} {pick : ∀ j, Pick (a i).leaf j}
    (hJ : 0 ≤ J) (ht : 0 < τ) (fit : plan.Fits hgt)
    (room : RoomForShot V.RankI f.N J Therm.front.width N)
    (crew : ∀ z, Crew VolumeComparison.tick atTop hgt (signal hgt z) 1 (M z))
    (casts : Casts (plan := plan) (F := F) gr E hi q ℓ M g book pick N J τ) :
    Physical (plan := plan) (F := F) gr E hi q ℓ M g book pick N
      (panelAmp V.RankI f.N J Therm.front.width) J τ := by
  intro m hm j ok
  let c : PacketChoices (a i).leaf U := ⟨F,P,book,pick⟩
  let wick := Wick.simple (one_le_two.trans (big i)) free
  let b := site c j wick (big i)
  let := ThermalInput.regular b.fuel
  let : Fact (FlagTests.FlagTemplateLaws b.fuel.C) := ⟨c.book.fuel_league wick (c.σ j)⟩
  obtain ⟨angle,basic,good,rev,sturdy,run⟩ := casts m hm j ok
  refine ⟨angle,basic,good,rev,sturdy,?_⟩
  intro z
  exact sector_of_casts hJ Therm.front.width_nonneg (by positivity) fit room
    crew good rev (run z).1 (run z).2

def CastPacket (gr : Grids free big G) (E : ArchCharts V) (hi : ℝ)
    (q : Post.Scope S.U (Choices a U)) (d : Desc a i)
    (plan : Plan (a i).SectorChart f.N)
    (N : ℕ) (α B J τ : ℝ) : Prop :=
  ∃ field : Finset qbar, ∀ F : PacketField (a i).leaf, F.Covers field →
    ∃ (ℓ : PrescribedBranch F.K) (M : ℕ → Reg ℕ)
      (g : ∀ z, (counter hgt M z).GateEvaluation (plan.inputsOf V.RankI) (Fleet Bool F.K)),
      ℓ.S true = hgt ^ d.β ∧ (∀ j, 0 < ℓ.S j) ∧
      (∀ z, Crew VolumeComparison.tick atTop hgt (signal hgt z) 1 (M z)) ∧
      (∀ᶠ z in atTop, ∀ᶠ b in atTop, ∃ r : VolumeComparison.Puiseux.GrowthBudget F.K ℓ.e,
          (∀ x, r.Carries (g z x b)) ∧
          VolumeComparison.tick b * r.pit ℓ.S ≤ N * signal hgt z ∧
          1/hgt + r.delta (VolumeComparison.tick b) (signal hgt z) ℓ.S ≤
            B * (a i).leaf.δ * hgt ^ α / hgt ^ d.β) ∧
      ∀ (P : ExactCosts.Prices F.K) (book : Book P U) pick,
        Casts (plan := plan) (F := F) gr E hi q ℓ M g book pick N J τ

def CastSupply (gr : Grids free big G) (E : ArchCharts V) (hi α : ℝ) : Prop :=
  ∀ f : HodgeBounds.Format, f.Valid α →
  ∃ᶠ J : ℝ in atTop, ∀ τ : ℝ, 0 < τ →
  ∃ᶠ N : ℕ in atTop, ∃ (B : ℝ) (q : Post.Scope S.U (Choices a U)), 0 < B ∧
    ∀ᶠ i in S.U, ∀ d : Desc a i, d.Fits f (k.height i) →
    ∀ plan : Plan (a i).SectorChart f.N, Ready (k.height i) d.plate plan →
      CastPacket gr E hi q d plan N α B J τ

set_option maxHeartbeats 810000 in
theorem CastSupply.supply {gr : Grids free big G} {E : ArchCharts V}
    (h : CastSupply gr E hi α) : Supply gr E hi α := by
  intro f valid
  refine ((h f valid).and_eventually (eventually_ge_atTop 0)).mono ?_
  rintro J ⟨orders,hJ⟩
  refine ⟨panelAmp V.RankI f.N J Therm.front.width,?_⟩
  intro τ ht
  refine ((orders τ ht).and_eventually (eventually_room V.RankI f.N J Therm.front.width)).mono ?_
  rintro N ⟨⟨B,q,hB,store⟩,space⟩
  refine ⟨B,q,hB,?_⟩
  filter_upwards [store] with i avail
  intro d fits plan ready
  obtain ⟨field,produce⟩ := avail d fits plan ready
  refine ⟨field,?_⟩
  intro F enough
  obtain ⟨ℓ,M,g,depth,pos,crew,bound,run⟩ := produce F enough
  exact ⟨ℓ,M,g,depth,pos,crew,bound,fun P book pick =>
    physical_of_casts (plan := plan) (F := F) hJ ht ready.plan space crew (run P book pick)⟩

theorem CastSupply.measured [Finite I]
    {gr : Grids free big G} {E : ArchCharts V} (h : CastSupply gr E hi α)
    (tr : S.Trace k) (plays : ∀ j, (E j).Plays R) :
    Post.Measured k Therm.front (Device.seen (ChartGrid.devices E G hi)) α :=
  supply_measured tr plays h.supply

end AbsoluteHodge.Bridge.K1
