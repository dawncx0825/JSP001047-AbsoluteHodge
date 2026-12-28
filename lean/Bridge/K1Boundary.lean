module
public import Bridge.K1Seen
public import OAI.NumberTheory.Transcendence.PeriodBounds.DiagramBounds.SlotGeometry

/-! Recover the coupon for one physical disk from the controlled
slot estimates along its boundary. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.K1
open OAI.NumberTheory.Transcendence PeriodBounds HodgeBounds FourierGates Filter Topology
open Schanuel.ShiftedLattice Schanuel.Presentation Schanuel.MovingFlags VolumeComparison PriceSelection
open HodgeBounds.DiagramBounds Seating Arena SeedCompilation
open scoped Alphabet

lemma inner_disk {S H k : ℝ} (h : S ≤ H*k) (hs : 0 ≤ S) :
    ∀ z : ℂ, ‖z‖ ≤ Real.exp (-H*k) → z ∈ specDom S := by
  intro z hz
  rw [specDom,Metric.mem_closedBall,dist_zero_right]
  exact hz.trans (Real.exp_le_exp.mpr (by linarith))

lemma inner_eventually {β₀ H : ℝ} (hβ : β₀ < 1) (hH : 0 < H) :
    ∀ᶠ k : ℝ in atTop, ∀ β ≤ β₀, k ^ β ≤ H * k := by
  have h := tendsto_rpow_neg_atTop (sub_pos.mpr hβ)
  filter_upwards [h.eventually_lt_const hH,eventually_ge_atTop (1:ℝ)] with k hk h1
  intro β hb
  have kp := zero_lt_one.trans_le h1
  apply (Real.rpow_le_rpow_of_exponent_le h1 hb).trans
  rw [neg_sub,Real.rpow_sub kp,Real.rpow_one,div_lt_iff₀ kp] at hk
  exact hk.le

variable [Digit] [OriginalSpaceLaws] [Arena.Facts]
    {I K : Type} [Field K] [NumberField K] {D : PD K I} {v : Draw D}
    {Y : Type} [Alphabet Y] [AddCommGroup Y]
    {B : Type} [Fintype B] {ι : B → Type} [∀ z, Finite (ι z)]
    {N : ℕ} {R : B → ℕ → Type} {p : Plan R N}
    {k : ℝ} {c : GateScale k}
    [c.fuel.Policy] [Fact (FlagTests.FlagTemplateLaws c.fuel.C)]
    {ℓ : PrescribedBranch K} {M : ℕ → Reg ℕ}
    {g : ∀ n, (counter k M n).GateEvaluation (p.inputsOf ι) (Fleet Bool K)}
    {r : c.fuel.SynchronizedShift c.fuel.A}
    {m : SampleProduct ι R Y} {q : Probe Y}
    {u : Invoice ι N} {J t T A ε L H : ℝ} {s : SeedCompilation.Stage} {a : SeedCompilation.Room}
    {Z : ℕ} {y : ℂ → c.fuel.A Y}

local notation "S" => ℓ.S true
local notation "d" => u.order k m p

set_option maxHeartbeats 750000 in
theorem seen_of_boundary (matchPrice : Matches c.pod v)
    (view : ∀ᶠ n in atTop, (job ℓ g d q J t n).View k n Z c.pod v.σ)
    (w : Issued u T J A ε s a)
    (he : 0 < ε) (hJ : 0 ≤ J) (hT : 0 ≤ T) (ht : 0 ≤ t) (hS : 0 ≤ S)
    (ready : Ready k m p) (inner : S ≤ H * k)
    (h : ScaledContinuity c ℓ v.σ g d q J t)
    (song : ℂ → ℝ → BlockStates ι R c.fuel.A)
    (angle : Spin → ℝ)
    (hc : ∀ θ, Clear s k m.src (song (swirl S θ) (angle θ)))
    {τ : ℝ}
    (tip : ∀ z, Tip r.season.L
      (slotFee ℓ v.σ g r (fun θ => song (swirl S θ) (angle θ)) J T a.t z) (a.t * A) τ)
    (tiny : s.factor * Fintype.card (B × Fin N) * τ ≤ ε/4)
    (disk : SpecAt T k S H (ε/16) (fun z θ => m.sample T (song z θ)) y)
    (sh : Shade r J S L (ε/4) y) :
    ∀ᶠ n in atTop, Seen (job ℓ g d q J t n) v k n Z H L ε (q.sought k t (y 0)) := by
  apply seen_of_shines (r := r) (δ := ε/4) matchPrice view
  exact curtain w he hJ hT ht hS ready (inner_disk inner hS) h hc tip
    (le_min tiny tiny) ⟨disk.holo,disk.caps⟩
    (fun θ => disk.circle _ (norm_swirl _ θ) (angle θ) (Set.mem_univ _))
    disk.center sh

end AbsoluteHodge.Bridge.K1
