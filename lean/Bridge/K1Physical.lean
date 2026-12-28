module
public import Bridge.K1Grid
public import Bridge.K1PostClear
public import OAI.NumberTheory.Transcendence.PeriodBounds.RegistryProofs

/-! A physical sector test is taken in the very arena of the selected
packet.  It has no quantifier over disks or probes.  Equality of the
chosen arenas transports a specializing disk, including its central value. -/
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

abbrev chamber (c : PacketChoices (a i).leaf U)
    (w : Wick hgt U) (hk : 2 ≤ hgt) (j : I) : Arena :=
  let b := site c j w hk
  letI := ThermalInput.regular b.fuel
  letI : Fact (FlagTests.FlagTemplateLaws b.fuel.C) := ⟨c.book.fuel_league w (c.σ j)⟩
  b.fuel.A

theorem Grids.chamber_eq (gr : Grids free big G) (E : ArchCharts V)
    (m : Choices a U) {c : PacketChoices (a i).leaf U} (hm : m i = c) (j : I) (hi : ℝ) :
    ((ChartGrid.devices E G hi m j).view.arch i) =
      chamber (a := a) (k := k) (i := i) c
        (Wick.simple (one_le_two.trans (big i)) free) (big i) j := by
  subst c
  exact congrFun (gr m j).2.2 i

def moved {A B : Arena} (h : A = B)
    (song : ℂ → ℝ → BlockStates V.RankI (a i).SectorChart A) :
    ℂ → ℝ → BlockStates V.RankI (a i).SectorChart B := h ▸ song

lemma moved_disk {A B : Arena} (h : A = B) {T r k H ε : ℝ} (n : ℕ) (p : Probe d.Y)
    (song : ℂ → ℝ → BlockStates V.RankI (a i).SectorChart A)
    (Y : ℂ → A d.Y) (hy : SpecAt T k r H ε (fun z θ => d.sample T (song z θ)) Y) :
    ∃ Z : ℂ → B d.Y, p.sought k n (Y 0) = p.sought k n (Z 0) ∧
      SpecAt T k r H ε (fun z θ => d.sample T (moved (a := a) (i := i) h song z θ)) Z := by
  subst B
  exact ⟨Y,rfl,hy⟩

lemma moved_clear {A B : Arena} (h : A = B)
    (song : ℂ → ℝ → BlockStates V.RankI (a i).SectorChart A)
    {z : ℂ} {θ K : ℝ}
    (ok : Clear s K d.plate.src (song z θ)) :
    Clear s K d.plate.src (moved (a := a) (i := i) h song z θ) := by
  subst B
  exact ok

def Physical {F : PacketField (a i).leaf} {P : ExactCosts.Prices F.K}
    (gr : Grids free big G) (E : ArchCharts V) (hi : ℝ)
    (q : Post.Scope S.U (Choices a U))
    (ℓ : PrescribedBranch F.K) (M : ℕ → Reg ℕ)
    (g : ∀ z, (counter hgt M z).GateEvaluation (plan.inputsOf V.RankI) (Fleet Bool F.K))
    (book : Book P U) (pick : ∀ j, Pick (a i).leaf j)
    (N : ℕ) (A J τ : ℝ) : Prop :=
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
      (∀ z, SectorTest
        (slotStudy ℓ (c.σ j) g b.fuel.ink (fun θ => song (swirl (ℓ.S true) θ) (angle θ)) J Therm.front.width z)
        A (τ^2/33))

set_option maxHeartbeats 850000 in
theorem primitive_of_physical [Finite I] {F : PacketField (a i).leaf} {P : ExactCosts.Prices F.K}
    {gr : Grids free big G} {E : ArchCharts V}
    {q : Post.Scope S.U (Choices a U)}
    (tr : S.Trace k) (plays : ∀ j, (E j).Plays R)
    (w : Issued v Therm.front.width J A δ s room) (fits : d.Fits f hgt)
    {ℓ : PrescribedBranch F.K} {M : ℕ → Reg ℕ}
    {g : ∀ z, (counter hgt M z).GateEvaluation (plan.inputsOf V.RankI) (Fleet Bool F.K)}
    {book : Book P U} {pick : ∀ j, Pick (a i).leaf j}
    (eq : ℓ.S true = hgt ^ d.β)
    (test : Physical (plan := plan) (F := F) gr E hi q ℓ M g book pick N A J τ)
    (n : ℕ) (p : Probe d.Y) (H : ℝ) :
    Primitive (plan := plan) (k := k) (d := d) (F := F) w ℓ M g book pick N n p τ H
      ((q.both (Post.chart_scope tr E plays G hi w.hT f)).within
        (Device.seen (ChartGrid.devices E G hi)) i) := by
  rintro m hm _ ⟨⟨j,rfl⟩,ok,quiet⟩ Y hy
  let c : PacketChoices (a i).leaf U := ⟨F,P,book,pick⟩
  let wick := Wick.simple (one_le_two.trans (big i)) free
  let b := site c j wick (big i)
  let := ThermalInput.regular b.fuel
  let : Fact (FlagTests.FlagTemplateLaws b.fuel.C) := ⟨c.book.fuel_league wick (c.σ j)⟩
  let orig := (ChartGrid.devices E G hi m j).view.sings t k.height f.C i
  have change := gr.chamber_eq E m hm j hi
  obtain ⟨Z,center,disk⟩ := moved_disk (d := d) change n p orig Y hy
  obtain ⟨angle,basic,good,reverb,sturdy,tests⟩ := test m hm j ok
  refine ⟨j,wick,big i,inferInstance,inferInstance,b.fuel.ink,
    moved (a := a) (i := i) change orig,angle,Z,basic,center,good,reverb,sturdy,?_,tests,?_⟩
  · intro θ
    exact moved_clear (d := d) change orig (quiet j d fits _ _)
  · rw [eq]
    exact disk


def PacketSupply (gr : Grids free big G) (E : ArchCharts V) (hi : ℝ)
    (q : Post.Scope S.U (Choices a U)) (d : Desc a i)
    (plan : Plan (a i).SectorChart f.N)
    (N : ℕ) (α B A J τ : ℝ) : Prop :=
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
        Physical (plan := plan) (F := F) gr E hi q ℓ M g book pick N A J τ

def Supply (gr : Grids free big G) (E : ArchCharts V) (hi α : ℝ) : Prop :=
  ∀ f : HodgeBounds.Format, f.Valid α →
  ∃ᶠ J : ℝ in atTop, ∃ A : ℝ, ∀ τ : ℝ, 0 < τ →
  ∃ᶠ N : ℕ in atTop, ∃ (B : ℝ) (q : Post.Scope S.U (Choices a U)), 0 < B ∧
    ∀ᶠ i in S.U, ∀ d : Desc a i, d.Fits f (k.height i) →
    ∀ plan : Plan (a i).SectorChart f.N, Ready (k.height i) d.plate plan →
      PacketSupply gr E hi q d plan N α B A J τ

set_option maxHeartbeats 1000000 in
theorem supply_measured [Finite I] {gr : Grids free big G} {E : ArchCharts V}
    (tr : S.Trace k) (plays : ∀ j, (E j).Plays R)
    (h : Supply gr E hi α) :
    Post.Measured k t (Device.seen (ChartGrid.devices E G hi)) α := by
  intro f valid H hH
  refine Eventually.of_forall fun n δ hδ => (h f valid).mono ?_
  rintro J ⟨A,order⟩
  refine ⟨A,?_⟩
  intro v s room w τ hτ
  refine (order τ hτ).mono ?_
  rintro N ⟨B,q,pos,loc⟩
  refine ⟨B,q.both (Post.chart_scope tr E plays G hi w.hT f),pos,?_⟩
  filter_upwards [loc] with i ready
  intro d fits plan ok p
  obtain ⟨field,produce⟩ := ready d fits plan ok
  refine ⟨field,?_⟩
  intro F enough
  obtain ⟨ℓ,M,g,depth,pos,crew,bound,run⟩ := produce F enough
  exact ⟨ℓ,M,g,depth,pos,crew,bound,fun P book pick =>
    primitive_of_physical (plan := plan) (F := F) tr plays w fits depth (run P book pick) n p H⟩


theorem Supply.edged [Finite I] [PeriodBounds.FlagTests.Optics] [ArrayRecovery]
    {gr : Grids free big G} {E : ArchCharts V} (h : Supply gr E hi α)
    (tr : S.Trace k) (plays : ∀ j, (E j).Plays R) :
    Edged k t α (Device.seen (ChartGrid.devices E G hi)) :=
  ChartGrid.from_post free tr E plays G (supply_measured tr plays h)

end AbsoluteHodge.Bridge.K1
