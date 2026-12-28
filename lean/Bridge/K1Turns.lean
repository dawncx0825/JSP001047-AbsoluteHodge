module
public import Bridge.K1Origin
import OAI.NumberTheory.Transcendence.PeriodBounds.Crossing.CyclicCrossingProofs

/-! The remaining slot estimates are the peak displacement and the
annular comparison. Each gate already satisfies the origin bound. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.K1
open OAI.NumberTheory.Transcendence PeriodBounds HodgeBounds FourierGates Filter Topology
open Schanuel.Circuit Schanuel.ShiftedLattice Schanuel.Presentation Schanuel.MovingFlags VolumeComparison PriceSelection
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


def Turns {F : ThermalInput} [F.Policy] [Fact (FlagTests.FlagTemplateLaws F.C)]
    {r : F.SynchronizedShift F.A} (s : Study r) (A h : ℝ) : Prop :=
  (∀ θ, ∀ᶠ b in r.season.L, ∀ U : AdmissibleGate (s.lab b.n) (s.lab b.n),
    U.mat = (s.action b.n θ).mat →
      dist (s.peak b θ) (run U (s.peak b θ)) ≤ tolerance A h * uMac F.k b.n) ∧
    (∀ᶠ n in atTop, ∀ x, 2 * (s.amp n)^2 ≤
      (∫ w, s.diag n (pair x w)^2 ∂circleMeasure) + h)

theorem casts_of_turns {F : ThermalInput} [F.Policy] [Fact (FlagTests.FlagTemplateLaws F.C)]
    {r : F.SynchronizedShift F.A} {s : Study r} {h : ℝ}
    (rad : ∀ θ, ∀ᶠ b in r.season.L, |s.radial b θ - s.amp b.n| ≤ tolerance A h)
    (cheap : ∀ᶠ n in atTop, ∀ θ, NearZero s (tolerance A h) n θ)
    (tr : Turns s A h) : CastControl s A h := by
  refine ⟨fun θ => ?_,tr.2⟩
  rw [←r.season.large,eventually_map] at cheap
  filter_upwards [rad θ,cheap,tr.1 θ] with b hr hz hp
  obtain ⟨u,mat,edge,o⟩ := hz θ
  exact ⟨hr,u,mat,edge,o,hp u mat⟩

def TurnTest (gr : Grids free big G) (E : ArchCharts V) (hi : ℝ)
    (scope : Post.Scope S.U (Choices a U))
    (q : ArithmeticGates T (windings plan)) (W : Bool → ℝ) (η J τ : ℝ)
    {F : PacketField (a i).leaf} (r : q.Receipt F.φ M X) : Prop :=
  let ℓ := r.branchAt W
  let g := evaluate q F.φ hgt η
  ∀ (P : ExactCosts.Prices F.K) (book : Book P U) (pick : ∀ j, Pick (a i).leaf j),
  let c : PacketChoices (a i).leaf U := ⟨F,P,book,pick⟩
  let wick := Wick.simple (one_le_two.trans (big i)) free
  ∀ (m : Choices a U) (hm : m i = c) (j : I), scope.good i m →
    let b := site c j wick (big i)
    letI := ThermalInput.regular b.fuel
    letI : Fact (FlagTests.FlagTemplateLaws b.fuel.C) := ⟨c.book.fuel_league wick (c.σ j)⟩
    let song := moved (a := a) (i := i) (gr.chamber_eq E m hm j hi)
      ((ChartGrid.devices E G hi m j).view.sings t k.height f.C i)
    ∃ angle : Spin → ℝ, ∀ z, Turns
        (slotStudy ℓ (c.σ j) g b.fuel.ink (fun θ => song (swirl (ℓ.S true) θ) (angle θ)) J Therm.front.width z)
        (panelAmp V.RankI f.N J Therm.front.width) (τ^2/33)

local notation "tol" => tolerance (panelAmp V.RankI f.N J Therm.front.width) (τ^2/33)

set_option maxHeartbeats 1200000 in
theorem slot_of_turns {gr : Grids free big G} {E : ArchCharts V} {ε : ℝ}
    {F : PacketField (a i).leaf} (r : q.Receipt F.φ M X)
    (hJ : 0 ≤ J) (hτ : 0 < τ)
    (small : Therm.front.width * (2 * J + Therm.front.width) * ε < tol ^ 2)
    (stage : (a i).AdmissibleStage T.m) (active : Engagement T (a i))
    (fit : plan.Fits hgt) (hf : ModeEstimates.Fit hgt η W D) (hd : ModeEstimates.Depth T W)
    (hs : Real.exp (-W true) < T.rs) (hz : Real.exp (-W false) < T.rw)
    (fee : ModeEstimates.fee T D M * η ≤ tol)
    (turn : TurnTest gr E hi Q q W η J τ (F := F) r)
    {R' : Post.Scope S.U (Choices a U)} (paid : ∀ m, R'.good i m → ArcPaid T f ε hi E G i m) :
    SlotTest gr E hi (Q.both R') q W η J τ (F := F) r := by
  unfold SlotTest
  intro ℓ g P book pick c wick m hm j ok
  obtain ⟨angle,hangle⟩ := turn P book pick m hm j ok.1
  let b := site c j wick (big i)
  let := ThermalInput.regular b.fuel
  let : Fact (FlagTests.FlagTemplateLaws b.fuel.C) := ⟨c.book.fuel_league wick (c.σ j)⟩
  refine ⟨angle,fun z => casts_of_turns ?_ ?_ (hangle z)⟩
  · exact fun θ => packet_radial (gr := gr) (F := F) r hJ hτ small P book pick m hm j
      (paid m ok.2) stage active fit hs angle z θ η
  · filter_upwards [cheap_gate r hf hd hs hz (active.tuned j (pick j)) fee] with n h θ
    exact near_slot (h.mono fun i hi => hi z)

end AbsoluteHodge.Bridge.K1
