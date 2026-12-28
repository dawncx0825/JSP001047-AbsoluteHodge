module
public import Bridge.K1Jobs
public import OAI.NumberTheory.Transcendence.PeriodBounds.DiagramBounds.ArithmeticSpecialization
public import OAI.NumberTheory.Transcendence.PeriodBounds.DiagramBounds.PreparedGeometry

/-! The archimedean input chosen at one packet uses the same embedding
and prices in the array and in the geometric chart. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.K1
open OAI.NumberTheory.Transcendence PeriodBounds HodgeBounds FourierGates Filter Topology
open Schanuel.ShiftedLattice Schanuel.Presentation Schanuel.MovingFlags VolumeComparison PriceSelection
open HodgeBounds.DiagramBounds

variable {I : Type} {U : Ultrafilter ℕ} {k : ℝ} {L : Leaf I}

abbrev site (c : PacketChoices L U) (i : I) (w : Wick k U) (hk : 2 ≤ k) : GateScale k :=
  GateScaleOf w hk (c.book.oil (c.σ i))

lemma site_matches [FieldComparison.CentroidCosts] [InterpolationSystem]
    (c : PacketChoices L U) (i : I) (w : Wick k U) (hk : 2 ≤ k) :
    Matches (site c i w hk).pod (c.draw i) :=
  ⟨⟨rfl,rfl,w.free,fun _ => rfl,c.book.fuel_league w _⟩,rfl,fun _ => HEq.rfl⟩

variable [Digit] [OriginalSpaceLaws] {K : Type} [Field K] [NumberField K] {D : PD K I}
    {c : GateScale k} [c.fuel.Policy] [Fact (FlagTests.FlagTemplateLaws c.fuel.C)]
    {P : SeedTable} {Y : Type} [Alphabet Y] [AddCommGroup Y]
    {ℓ : PrescribedBranch K} {M : ℕ → Reg ℕ}
    {g : ∀ n, (counter k M n).GateEvaluation P (Fleet Bool K)}
    {d : SeedPreparation P Y} {q : Probe Y} {J t : ℝ}
    {r : c.fuel.SynchronizedShift c.fuel.A} {v : Draw D}
    {H B δ ε : ℝ} {N : ℕ} {y : ℂ → c.fuel.A Y}

theorem seen_of_shines (matchPrice : Matches c.pod v)
    (view : ∀ᶠ n in atTop, (job ℓ g d q J t n).View k n N c.pod v.σ)
    (h : ∀ᶠ b in r.season.L, Shines ℓ v.σ g d q J t r y B H ε δ b) :
    ∀ᶠ n in atTop, Seen (job ℓ g d q J t n) v k n N H B ε (q.sought k t (y 0)) := by
  filter_upwards [view,r.season.showtime h] with n hv hn
  obtain ⟨b,rfl,hb⟩ := hn
  refine ⟨c.pod,matchPrice,hv,c.fuel.Bin,?_,hb.disc⟩
  exact (show Mask.Full c.fuel.Bin from inferInstance)

end AbsoluteHodge.Bridge.K1
