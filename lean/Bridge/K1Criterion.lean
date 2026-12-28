module
public import Bridge.K1Circuit
public import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.SectorMarkings

/-! A pointwise criterion for the positive-length comparison.
The order and the layout are supplied by the static compiler. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.K1
open OAI.NumberTheory.Transcendence PeriodBounds HodgeBounds FourierGates Filter Topology
open Schanuel.ShiftedLattice Schanuel.Presentation Schanuel.MovingFlags VolumeComparison PriceSelection
open HodgeBounds.DiagramBounds Seating Arena SeedCompilation

variable [Digit] [OriginalSpaceLaws] [Arena.Facts] [FieldComparison.CentroidCosts]
    {I ι : Type} {U : Ultrafilter ℕ} {V : Chapel} {a : ι → Hour V I}
    {u : Ultrafilter ι} (k : LogScale u) (t : Therm)
    (sees : Choices a U → EvaluationWindow a → Prop)

/-- Uniformity is only required for the cost and the disk losses. The
gate circuit can depend on the diagram, slot assignment and probe. -/
def Circuits (α : ℝ) : Prop :=
  ∀ f : HodgeBounds.Format, f.Valid α → ∀ H : ℝ, 0 < H →
  ∀ᶠ n : ℕ in atTop, ∀ δ : ℝ, 0 < δ →
  ∃ᶠ J : ℝ in atTop, ∃ A : ℝ, ∀ (v : Invoice V.RankI f.N) s room
    (w : Issued v t.width J A δ s room),
  ∃ᶠ N : ℕ in atTop, ∃ L B : ℝ, 1 ≤ L ∧ 0 < B ∧
    ∀ᶠ i in (u : Filter ι), ∀ d : Desc a i, d.Fits f (k.height i) →
    ∀ plan : Plan (a i).SectorChart f.N, Ready (k.height i) d.plate plan →
    ∀ p : Probe d.Y, Encoded (k := k) (plan := plan) (d := d) w p N n α B L H sees

set_option maxHeartbeats 950000 in
theorem preparation_of_circuits [ResidueTerms.Claims] {α : ℝ} (h : Circuits k t sees α) :
    Preparation k t sees α := by
  intro f valid H hH
  filter_upwards [h f valid H hH] with n orders
  intro δ hd
  obtain ⟨J,⟨A,produce⟩,hj,hv⟩ :=
    ((orders δ hd).and_eventually ((eventually_ge_atTop 0).and
      (issue V.RankI f.N t.width_nonneg hd))).exists
  obtain ⟨v,s,room,w⟩ := hv A
  obtain ⟨N,⟨L,B,hL,hB,localData⟩,reserve⟩ :=
    ((produce v s room w).and_eventually (eventually_large v.recipe J n v.budget)).exists
  refine ⟨N,L,δ/16,B,hL,by positivity,hB,?_⟩
  filter_upwards [localData, k.grows (inner_eventually valid.hi hH),
    k.grows (eventually_ge_atTop 1)] with i hi inner big
  intro d fits p
  obtain ⟨plan,hp⟩ := available (fun j => (a i).nonempty_grip j 0) d.plate f.N (k.height i)
  have ready := (hp big).2 fits.src
  exact prepared_of_circuit w hd hj t.width_nonneg ready (inner d.β fits.β.2)
    reserve (hi d fits plan ready p)

end AbsoluteHodge.Bridge.K1
