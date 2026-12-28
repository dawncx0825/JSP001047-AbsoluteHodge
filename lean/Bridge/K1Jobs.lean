module
public import Bridge.K1Tickets

/-! Pass from single-embedding realizations to the arithmetic specialization
estimate. The two embeddings share the same jobs and ticket at each level. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.K1
open OAI.NumberTheory.Transcendence PeriodBounds HodgeBounds FourierGates Filter Topology
open Schanuel ShiftedLattice MovingFlags VolumeComparison PriceSelection
open scoped OAI.Analysis.Harmonic

variable [FieldComparison.CentroidCosts] [InterpolationSystem]
    {I ι : Type} {U : Ultrafilter ℕ}

abbrev Choices [Digit] {V : Chapel} (a : ι → Hour V I) (U : Ultrafilter ℕ) :=
  ∀ i, PacketChoices (a i).leaf U

/-- A ticket-free realization at one embedding. -/
def Seen {K : Type} [Field K] [NumberField K] {D : PD K I}
    (j : Job K) (v : Draw D) (k : ℝ) (n N : ℕ) (H L ε r : ℝ) : Prop :=
  ∃ F : Pod ℕ, Matches F v ∧ j.View k n N F v.σ ∧
    ∃ (m : Mask (Safe F.b.arch)) (_ : Mask.Full m), ∃ f, j.Disc F v.σ m k n H L ε r f

variable [Digit] {V : Chapel} {a : ι → Hour V I} {u : Ultrafilter ι}
    (k : LogScale u) (t : Therm) (sees : Choices a U → EvaluationWindow a → Prop)

/-- Data local to one index and one enlarged field. -/
def Prepared (α : ℝ) (f : Format) (H L δ ε B : ℝ) (N n : ℕ)
    (i : ι) (d : Desc a i) (p : Probe d.Y) : Prop :=
  ∃ s : Finset qbar, ∀ F : PacketField (a i).leaf, F.Covers s →
  ∀ (P : ExactCosts.Prices F.K) (free : U.toFilter ≤ atTop),
  ∃ j : ℕ → Job F.K,
    (∀ᶠ z in atTop, (j z).S true = k.height i ^ d.β ∧
      ∃ X : ℝ, X ≤ B * (a i).leaf.δ * k.height i ^ α / k.height i ^ d.β ∧
        (j z).Setup (k.height i) z N X) ∧
    ∀ book pick, let c : PacketChoices (a i).leaf U := ⟨F,P,book,pick⟩
      ∀ m : Choices a U, m i = c → ∀ x : EvaluationWindow a, sees m x →
      ∀ Y : ℂ → x.arch i d.Y, SpecAt t.width (k.height i) (k.height i ^ d.β) H ε
        (fun z θ => d.sample t.width (x.sings t k.height f.C i z θ)) Y →
      ∀ᶠ z in atTop, ∃ r : I,
        Seen (j z) (c.draw r) (k.height i) z N H L δ (p.sought (k.height i) n (Y 0))

def Preparation (α : ℝ) : Prop :=
  ∀ f : Format, f.Valid α → ∀ H : ℝ, 0 < H →
  ∀ᶠ n : ℕ in atTop, ∀ δ : ℝ, 0 < δ →
  ∃ (N : ℕ) (L ε B : ℝ), 1 ≤ L ∧ 0 < ε ∧ 0 < B ∧
    ∀ᶠ i in (u : Filter ι), ∀ d : Desc a i, d.Fits f (k.height i) →
    ∀ p : Probe d.Y, Prepared k t sees α f H L δ ε B N n i d p

variable [JointSelection] [RationalTests.Stock] [Finite I] [ArrayRecovery]

set_option maxHeartbeats 950000 in
theorem probes_of_jobs (free : U.toFilter ≤ atTop) {α : ℝ} (h : Preparation k t sees α) :
    RayEstimate (tickets a free) k t sees α := by
  classical
  intro f valid H hH
  filter_upwards [h f valid H hH] with n prep
  intro δ hδ
  have small : 0 < δ / 100 := by positivity
  obtain ⟨N,L,ε,B,hL,hε,hB,prepared⟩ := prep _ small
  obtain ⟨T,hT,pay⟩ := ArrayRecovery.estimate N H L f.βhi _ hH hL valid.hi small
  refine ⟨ε,T*B,hε,mul_pos hT hB,?_⟩
  filter_upwards [prepared,k.grows pay,k.grows.eventually (eventually_ge_atTop 1)]
    with i hi issue big
  intro d hd p
  obtain ⟨s,realize⟩ := hi d hd p
  let cost := T * B * k.height i ^ (1 + α - 2 * f.βlo)
  change Permit cost _
  refine ⟨s,fun F hF P hu => ?_⟩
  obtain ⟨j,setup,view⟩ := realize F hF P hu
  let D := F.pd P U hu
  let good (z : ℕ) := (j z).S true = k.height i ^ d.β ∧
    ∃ X : ℝ, X ≤ B * (a i).leaf.δ * k.height i ^ α / k.height i ^ d.β ∧
      (j z).Setup (k.height i) z N X
  have emit (z : ℕ) : ∃ v : Ticket D Spin,
      v.Printed (hue Bool) cost ∧
      (good z → (j z).Tight v (k.height i) z N H L (δ/100)) := by
    by_cases ok : good z
    · obtain ⟨hs,X,hX,cert⟩ := ok
      obtain ⟨v,pr,ht⟩ := issue D (j z) z d.β X hs hd.β.2 cert
      refine ⟨v,pr.weaken ?_,fun _ => ht⟩
      rw [hs]
      exact ticket_bound hT hB big (a i).leaf.pos hd.β.1 hX
    · exact ⟨⊤,Ticket.Printed.top.weaken (by unfold cost; positivity),fun h => (ok h).elim⟩
  choose v pr tight using emit
  refine ⟨v,pr,?_⟩
  intro book pick c paid m hm x y hx hy Y Z hY hZ
  have X := view book pick m hm x hx Y hY
  have Z' := view book pick m hm y hy Z hZ
  obtain ⟨z,hv,hg,⟨r,F₁,m₁,w₁,d₁⟩,s,F₂,m₂,w₂,d₂⟩ :=
    (paid.and_eventually (setup.and (X.and Z'))).exists
  have near := tight z hg _ _
    ⟨F₁,c.draw r,m₁,hv r,w₁,d₁⟩ ⟨F₂,c.draw s,m₂,hv s,w₂,d₂⟩
  exact near.trans (by linarith)

end AbsoluteHodge.Bridge.K1
