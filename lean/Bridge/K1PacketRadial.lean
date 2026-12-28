module
public import Bridge.K1ArcPayout

/-! The radial part of Steady on the physical packet. The error is
uniform in the slot and independent of the choice of lift of the phase. -/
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


local notation "tol" => tolerance (panelAmp V.RankI f.N J Therm.front.width) (τ^2/33)

lemma arc_tolerance (hτ : 0 < τ) :
    ∃ ε > 0, Therm.front.width * (2 * J + Therm.front.width) * ε < tol ^ 2 := by
  have h : 0 < tol := tolerance_pos (by positivity)
  have co : Continuous (fun ε => Therm.front.width * (2 * J + Therm.front.width) * ε) := by fun_prop
  have small : Therm.front.width * (2 * J + Therm.front.width) * 0 < tol ^ 2 := by rw [mul_zero]; positivity
  have e : ∀ᶠ ε in 𝓝[>] (0:ℝ), Therm.front.width * (2 * J + Therm.front.width) * ε < tol ^ 2 :=
    mem_nhdsWithin_of_mem_nhds (co.continuousAt.eventually (gt_mem_nhds small))
  exact (eventually_mem_nhdsWithin.and e).exists

set_option maxHeartbeats 900000 in
theorem packet_radial {gr : Grids free big G} {E : ArchCharts V} {ε : ℝ}
    {F : PacketField (a i).leaf} (r : q.Receipt F.φ M X)
    (hJ : 0 ≤ J) (hτ : 0 < τ)
    (small : Therm.front.width * (2 * J + Therm.front.width) * ε < tol ^ 2)
    (P : ExactCosts.Prices F.K) (book : Book P U) (pick : ∀ j, Pick (a i).leaf j)
    (m : Choices a U) (hm : m i = (⟨F,P,book,pick⟩ : PacketChoices (a i).leaf U)) (j : I)
    (paid : ArcPaid T f ε hi E G i m)
    (stage : (a i).AdmissibleStage T.m) (active : Engagement T (a i))
    (fit : plan.Fits hgt) (hs : Real.exp (-W true) < T.rs)
    (angle : Spin → ℝ) (z : V.J × Fin f.N) (θ : Spin) (η : ℝ) :
    let ℓ := r.branchAt W
    let g := evaluate q F.φ hgt η
    let c : PacketChoices (a i).leaf U := ⟨F,P,book,pick⟩
    let wick := Wick.simple (one_le_two.trans (big i)) free
    let b := site c j wick (big i)
    letI := ThermalInput.regular b.fuel
    letI : Fact (FlagTests.FlagTemplateLaws b.fuel.C) := ⟨c.book.fuel_league wick (c.σ j)⟩
    let song := moved (a := a) (i := i) (gr.chamber_eq E m hm j hi)
      ((ChartGrid.devices E G hi m j).view.sings t k.height f.C i)
    let F := slotStudy ℓ (c.σ j) g b.fuel.ink (fun θ => song (swirl (ℓ.S true) θ) (angle θ))
      J Therm.front.width z
    ∀ᶠ y in b.fuel.ink.season.L, |F.radial y θ - F.amp y.n| ≤ tol := by
  intro ℓ g c wick b
  let := ThermalInput.regular b.fuel
  let : Fact (FlagTests.FlagTemplateLaws b.fuel.C) := ⟨c.book.fuel_league wick (c.σ j)⟩
  have sw : ‖swirl (ℓ.S true) θ‖ < T.rs := by rw [norm_swirl];exact hs
  have pay := paid stage active j plan fit _ sw (angle θ) z
  exact slot_radial (u := swirl (ℓ.S true)) (angle := angle) (θ := θ)
    ℓ (c.σ j) g b.fuel.ink (gr.chamber_eq E m hm j hi)
    hJ (tolerance_pos (by positivity)) small pay

end AbsoluteHodge.Bridge.K1
