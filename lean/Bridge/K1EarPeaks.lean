module
public import Bridge.K1EarTarget
public import Bridge.K1MeshSlot
import OAI.NumberTheory.Transcendence.PeriodBounds.Crossing.CyclicCrossingProofs

@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.K1
open OAI.NumberTheory.Transcendence PeriodBounds HodgeBounds FourierGates Filter Topology
open Schanuel.Circuit Schanuel.ShiftedLattice Schanuel.Presentation Schanuel.MovingFlags VolumeComparison PriceSelection
open HodgeBounds.DiagramBounds Seating Arena SeedCompilation PP LimitStates
open OAI.Analysis.Harmonic MeasureTheory
open Puiseux MarkedSystems
open scoped Alphabet

attribute [local instance] OriginalSpaceLaws.holds FullBand.Core.holds Arena.Facts.holds
  StateSpace.CoreLaw.holds FieldComparison.CentroidCosts.holds GlobalRecentering.holds
variable [Digit] {I : Type} {U : Ultrafilter ℕ} {V : Chapel} {a : ℕ → Hour V I}
    {S : Scale ℕ} {k : LogScale S.U} {N n R : ℕ} {f : HodgeBounds.Format}
    {i : ℕ} {d : Desc a i} {p : Probe d.Y}
    {plan : Plan (a i).SectorChart f.N} {v : Invoice V.RankI f.N}
    {s : SeedCompilation.Stage} {room : SeedCompilation.Room}
    {α H δ B τ A J hi : ℝ}
    {big : ∀ i, 2 ≤ k.height i}

local notation "hgt" => k.height i
local notation "t" => Therm.front

open CompositeHeights

variable {T : Tent V} {Q : Post.Scope S.U (Choices a U)}
    {q : ArithmeticGates T (windings plan)} {η : ℝ} {W : Bool → ℝ}
    {M D : ℕ} {X : ℝ}

set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 220000
local notation "amp" => panelAmp V.RankI f.N J Therm.front.width
local notation "tol" => tolerance (panelAmp V.RankI f.N J Therm.front.width) (τ^2/33)

/-- Only the displacement of the peak is tested here. -/
def PeakOnly {F : ThermalInput} [F.Policy] [Fact (FlagTests.FlagTemplateLaws F.C)]
    {r : F.SynchronizedShift F.A} (s : Study r) (A h : ℝ) : Prop :=
  ∀ θ, ∀ᶠ b in r.season.L, ∀ U : AdmissibleGate (s.lab b.n) (s.lab b.n),
    U.mat = (s.action b.n θ).mat →
      dist (s.peak b θ) (run U (s.peak b θ)) ≤ tolerance A h * uMac F.k b.n

def EarPeaks (k : LogScale S.U) (big : ∀ i, 2 ≤ k.height i)
    (q : ArithmeticGates T (windings plan)) (W : Bool → ℝ) (η J τ : ℝ)
    {F : PacketField (a i).leaf} (r : q.Receipt F.φ M X)
    {P : ExactCosts.Prices F.K} (book : Book P U) (pick : ∀ j, Pick (a i).leaf j)
    (x : EvaluationWindow a) : Prop :=
  let c : PacketChoices (a i).leaf U := ⟨F,P,book,pick⟩
  let j := x.packet i
  let ℓ := r.branchAt W
  let g := evaluate q F.φ (k.height i) η
  ∀ wick : Wick (k.height i) U,
    let b := site c j wick (big i)
    letI : Fact (FlagTests.FlagTemplateLaws b.fuel.C) := ⟨c.book.fuel_league wick (c.σ j)⟩
    ∀ (_ : b.fuel.Policy) (change : x.arch i = b.fuel.A),
    let song := moved (a := a) (i := i) change (x.sings t k.height f.C i)
    ∃ angle : Spin → ℝ, ∀ z, PeakOnly
        (slotStudy ℓ (c.σ j) g b.fuel.ink (fun θ => song (swirl (ℓ.S true) θ) (angle θ))
          J Therm.front.width z) (panelAmp V.RankI f.N J Therm.front.width) (τ^2/33)

variable {E : ArchCharts V} {ε : ℝ} {x y : Choices a U → EvaluationWindow a}
def LocalPeaks (k : LogScale S.U) (big : ∀ i, 2 ≤ k.height i)
    (T : Tent V) (f : HodgeBounds.Format) (α : ℝ) (M : ℕ) (J τ η : ℝ)
    (i : ℕ) (m : Choices a U) (z : EvaluationWindow a) : Prop :=
  Engagement T (a i) →
  Service T (a i) (k.height i) (seatCount V f.N) M (allowance k a α i) ∅ →
  ∀ d : Desc a i, d.Fits f (k.height i) →
  ∀ plan : Plan (a i).SectorChart f.N, Ready (k.height i) d.plate plan →
  ∀ q : ArithmeticGates T (windings plan), q.e = bandRoot V (k.height i) (seatCount V f.N) →
  q.HodgeEstimate (windEncore T I) (k.height i) (seatCount V f.N) M (allowance k a α i) ∅ →
  ∀ (F : PacketField (a i).leaf) (r : q.Receipt F.φ M (allowance k a α i))
    (P : ExactCosts.Prices F.K) (book : Book P U) (pick : ∀ j, Pick (a i).leaf j),
    m i = (⟨F,P,book,pick⟩ : PacketChoices (a i).leaf U) →
    EarPeaks (S := S) k big q (depths f.C (k.height i) d.β) η J τ (F := F) r book pick z

def PeakEstimates (k : LogScale S.U) (big : ∀ i, 2 ≤ k.height i)
    (a : ℕ → Hour V I) (U : Ultrafilter ℕ) (E : ArchCharts V) (α : ℝ) (T : Tent V) : Prop :=
  ∀ f : HodgeBounds.Format, f.Valid α →
  ∀ᶠ M in atTop, ∃ᶠ J : ℝ in atTop, ∀ τ : ℝ, 0 < τ →
  ∃ᶠ η in 𝓝[>] (0:ℝ), ∀ (m : Choices a U) (z : EvaluationWindow a),
    seesEar (k := k) big Therm.front E m z →
    ∀ᶠ i in S.U, LocalPeaks (S := S) k big T f α M J τ η i m z

theorem ears_of_peaks (mesh : MeshPrinciple)
    (peaks : PeakEstimates (S:=S) k big a U E α T) :
    EarEstimates (S:=S) k big a U E α T := by
  intro f valid
  filter_upwards [peaks f valid] with M orders
  refine (orders.and_eventually (eventually_ge_atTop 0)).mono ?_
  intro J hJ τ ht
  have pos : 0 < τ^2 / 33 := by positivity
  have cost := mean_eventually T valid.pos pos (cap f) M J Therm.front.width
    (panelAmp V.RankI f.N J Therm.front.width)
  refine ((hJ.1 τ ht).and_eventually (cost.and (fee_small (f:=f) (J:=J) T M ht))).mono ?_
  intro η rate m z obs
  filter_upwards [rate.1 m z obs,k.grows rate.2.1,
    depth_fit (T:=T) big valid rate.2.2.1 rate.2.2.2.1] with i high budget fit
  intro act serve d fits plan ready q he est F r P book pick hm wick b pol change
  obtain ⟨angle,peak⟩ := high act serve d fits plan ready q he est F r P book pick hm wick pol change
  refine ⟨angle,fun l => ⟨peak l,?_⟩⟩
  let c : PacketChoices (a i).leaf U := ⟨F,P,book,pick⟩
  let j := z.packet i
  letI : Fact (FlagTests.FlagTemplateLaws b.fuel.C) := ⟨c.book.fuel_league wick (c.σ j)⟩
  have hp := act.tuned j (pick j)
  obtain ⟨hf,pool⟩ := fit d.β fits.β
  have hz := pool.w.trans (T.c_lt.trans T.c'_rw)
  obtain ⟨ρ,_,rev⟩ := reverb_gate (D:=cap f) q (big i) hf.pos serve.acct serve.norm
    ready.plan he (fun j => (est.valid j).ready) hp pool.s hz b r 1 zero_lt_one
  exact mesh_slot (z:=l) (c:=b) r (fun θ => moved (a:=a) (i:=i) change (z.sings t k.height f.C i) (swirl ((r.branchAt (depths f.C (k.height i) d.β)).S true) θ) (angle θ)) mesh hp (act.acts j (pick j)) hJ.2 Therm.front.width_nonneg
    pool.toDepth hf ready.plan pool.s budget.1 T.eye (budget.2 l.1) rev

#print axioms ears_of_peaks
end AbsoluteHodge.Bridge.K1
