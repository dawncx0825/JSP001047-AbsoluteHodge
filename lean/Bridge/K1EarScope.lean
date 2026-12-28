module
public import Bridge.K1WitnessPair
public import Bridge.K1TurnSupply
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

variable {E : ArchCharts V} {ε : ℝ}

def PayAt (k : LogScale S.U) (T : Tent V) (f : HodgeBounds.Format) (ε : ℝ)
    (i : ℕ) (x : EvaluationWindow a) : Prop :=
  (a i).AdmissibleStage T.m → Engagement T (a i) →
    ∀ plan : Plan (a i).SectorChart f.N, plan.Fits (k.height i) →
    ∀ s : ℂ, ‖s‖ < T.rs → ∀ φ : ℝ, ∀ z,
      SlotPayout (a := a) (i := i) t (x.motifs i) plan (x.pick i) (f.C * k.height i) s φ z
        (ε * Real.log (k.height i))

set_option maxHeartbeats 900000 in
theorem pay_at (chosen : Digit.val = 2 ∨ Digit.val = 5)
    (v : f.Valid α) (hε : 0 < ε) {m : Choices a U} {x : EvaluationWindow a}
    (ear : seesEar (k := k) big t E m x) :
    ∀ᶠ i in S.U, PayAt (S := S) k T f ε i x := by
  let D := max (panelWidth V.RankI f.N) (f.C+1)
  have scores : ∀ᶠ i in S.U, ∀ b, ∀ r : Region,
      width (Keys (V.RankI b) r) ≤ D * Real.log (k.height i) →
      ∀ point, (V.f b).P.base point ∈ T.m.S → (V.f b).P.Admits D (k.height i) point →
      Payout t (x.motifs i b r point) (width (Keys (V.RankI b) (r.high 0)))
        (ε * Real.log (k.height i)) := by
    rw [eventually_all]
    intro b
    obtain ⟨s,hs,ev⟩ := ear_bounds chosen ear b T.m.compact D
    exact (ev ε hε).mono fun i h r hr x hx => h r hr x (subset_of_mem_nhdsSet hs hx)
  have grow := (Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp
    (k.grows.const_mul_atTop v.pos)))
  filter_upwards [scores,grow.eventually (gt_mem_nhds (lt_min T.m.good T.m.size_pos))]
    with i score small stage active p fit s hs φ z
  have hk : 1 < k.height i := one_lt_two.trans_le (big i)
  have good := arc_admits (k.height i) D hk.le v.pos (le_max_right ..) small stage active
    (x.pick i) z.1 s hs φ
  exact score z.1 (p.bin z).r ((panel_width (ι := V.RankI) hk fit z).trans
    (mul_le_mul_of_nonneg_right (le_max_left ..) (Real.log_pos hk).le)) _ good.1 good.2

def clearedPair (chosen : Digit.val = 2 ∨ Digit.val = 5)
    {x y : Choices a U → EvaluationWindow a}
    (hx : ∀ m, seesEar (k := k) big t E m (x m)) (hy : ∀ m, seesEar (k := k) big t E m (y m))
    (ht : s.T = Therm.front.width) (T : Tent V) (v : f.Valid α) (hε : 0 < ε) :
    Post.Scope S.U (Choices a U) where
  good i m := ∀ z, pairViews x y m z →
    PayAt (S := S) k T f ε i z ∧ ∀ d : Desc a i, d.Fits f (k.height i) →
      ∀ p θ, Clear s (k.height i) d.plate.src (z.sings t k.height f.C i p θ)
  often m := by
    filter_upwards [pay_at (T := T) chosen v hε (hx m),pay_at (T := T) chosen v hε (hy m),
      Post.profile_clear (ear_profiled chosen (hx m)) big ht f,
      Post.profile_clear (ear_profiled chosen (hy m)) big ht f] with i a b c d
    rintro z (rfl|rfl)
    · exact ⟨a,c⟩
    · exact ⟨b,d⟩

theorem at_site {m : Choices a U} {x : EvaluationWindow a}
    (ear : seesEar (k := k) big t E m x) {c : PacketChoices (a i).leaf U} (eq : m i = c) :
    c.d.sel (x.pick i) = c.σ (x.packet i) ∧
    ∃ wick : Wick hgt U,
      let b := site c (x.packet i) wick (big i)
      letI : Fact (FlagTests.FlagTemplateLaws b.fuel.C) := ⟨c.book.fuel_league wick (c.σ (x.packet i))⟩
      ∃ _ : b.fuel.Policy, x.arch i = b.fuel.A := by
  subst c
  obtain ⟨r,W,_,rfl⟩ := ear
  exact ⟨r.agree i,r.wick i,r.policy i,rfl⟩

#print axioms clearedPair
#print axioms at_site
end AbsoluteHodge.Bridge.K1
