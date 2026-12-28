module
public import Bridge.K1Shade
public import Bridge.K1Tip
public import Bridge.K1Criterion

/-! Single-gate arithmetic and pointwise sector measurements suffice.
The disk loss, the copy count and the tolerances are chosen uniformly
before the outer index, on the prescribed side of each quantifier. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.K1
open OAI.NumberTheory.Transcendence PeriodBounds HodgeBounds FourierGates Filter Topology
open Schanuel.ShiftedLattice Schanuel.Presentation Schanuel.MovingFlags VolumeComparison PriceSelection
open HodgeBounds.DiagramBounds Seating Arena SeedCompilation
open OAI.Analysis.Harmonic MeasureTheory
open scoped Alphabet

variable [Digit] [OriginalSpaceLaws] [Arena.Facts] [FieldComparison.CentroidCosts]

structure SectorTest {F : ThermalInput} [F.Policy] [Fact (FlagTests.FlagTemplateLaws F.C)]
    {r : F.SynchronizedShift F.A} (s : Study r) (A h : ℝ) : Prop where
  amp : ∀ n, s.amp n ≤ A
  continuous : ∀ n, Continuous (s.diag n)
  close : ∃ d > 0, ∀ n θ θ', dist θ' θ ≤ d → |s.diag n θ ^ 2 - s.diag n θ' ^ 2| ≤ h
  point : ∀ θ, ∀ᶠ b in r.season.L,
    -h ≤ gap (s.amp b.n) (s.diag b.n) θ ∧ s.Scored h b θ
  mean : ∀ᶠ n in atTop, ∀ x, 2 * (s.amp n)^2 ≤
    (∫ w, s.diag n (pair x w)^2 ∂circleMeasure) + h

omit [Arena.Facts] [FieldComparison.CentroidCosts] in
lemma SectorTest.tip {F : ThermalInput} [F.Policy] [Fact (FlagTests.FlagTemplateLaws F.C)]
    {r : F.SynchronizedShift F.A} {s : Study r} {A τ : ℝ} {t : unitInterval}
    (h : SectorTest s A (τ^2/33)) (hk : 1 < F.k) (hp : 0 < (t : ℝ)) (ht : 0 ≤ τ) :
    Tip r.season.L (fun b θ => s.fee b θ t) (t*A) τ :=
  tip_of_average hk hp ht (by positivity) (by linarith only)
    h.amp h.continuous h.close h.point h.mean

variable {I ι : Type} {U : Ultrafilter ℕ} {V : Chapel} {a : ι → Hour V I}
    {u : Ultrafilter ι} {k : LogScale u} {t : Therm}
    {sees : Choices a U → EvaluationWindow a → Prop}
    {α H L δ B τ : ℝ} {N n : ℕ} {f : HodgeBounds.Format}
    {i : ι} {d : Desc a i} {p : Probe d.Y}
    {plan : Plan (a i).SectorChart f.N} {v : Invoice V.RankI f.N}
    {s : SeedCompilation.Stage} {room : SeedCompilation.Room} {A J : ℝ}

local notation "hgt" => k.height i
local notation "dish" => v.order hgt d.plate plan

def Primitive {F : PacketField (a i).leaf} {P : ExactCosts.Prices F.K}
    (_w : Issued v t.width J A δ s room)
    (ℓ : PrescribedBranch F.K) (M : ℕ → Reg ℕ)
    (g : ∀ z, (counter hgt M z).GateEvaluation (plan.inputsOf V.RankI) (Fleet Bool F.K))
    (book : Book P U) (pick : ∀ j, Pick (a i).leaf j)
    (N n : ℕ) (p : Probe d.Y) (τ H : ℝ) (sees : Choices a U → EvaluationWindow a → Prop) : Prop :=
  let c : PacketChoices (a i).leaf U := ⟨F,P,book,pick⟩
  ∀ m : Choices a U, m i = c → ∀ x : EvaluationWindow a, sees m x →
  ∀ Y : ℂ → x.arch i d.Y,
    SpecAt t.width hgt (hgt ^ d.β) H (δ/16)
      (fun z θ => d.sample t.width (x.sings t k.height f.C i z θ)) Y →
    ∃ j : I, ∃ (wick : Wick hgt U) (hk : 2 ≤ hgt),
    let b := site c j wick hk
    ∃ (_ : b.fuel.Policy) (_ : Fact (FlagTests.FlagTemplateLaws b.fuel.C)),
    ∃ r : b.fuel.SynchronizedShift b.fuel.A,
    ∃ (song : ℂ → ℝ → BlockStates V.RankI (a i).SectorChart b.fuel.A)
      (angle : Spin → ℝ) (Z : ℂ → b.fuel.A d.Y)
      (basic : ℕ → ∀ X : Reg ℕ, Fleet Bool F.K X → Prop),
      p.sought hgt n (Y 0) = p.sought hgt n (Z 0) ∧
      (∀ n z, basic n _ (g n z)) ∧
      (∀ ε : ℝ, 0 < ε → ∃ ρ > (0 : ℝ), ∀ z,
        Jet.Reverb N ε ρ (signal hgt z) ℓ (c.σ j) b.pod (basic z)) ∧
      (∀ᶠ z in atTop, ∀ᶠ m in atTop, ∀ x, ℓ.Sturdy (c.σ j)
        (VolumeComparison.tick m) (N * signal hgt z) (g z x m)) ∧
      (∀ θ, Clear s hgt d.plate.src (song (swirl (ℓ.S true) θ) (angle θ))) ∧
      (∀ z, SectorTest
        (slotStudy ℓ (c.σ j) g r (fun θ => song (swirl (ℓ.S true) θ) (angle θ)) J t.width z)
        A (τ^2/33)) ∧
      SpecAt t.width hgt (ℓ.S true) H (δ/16) (fun z θ => d.sample t.width (song z θ)) Z

def GateData (w : Issued v t.width J A δ s room)
    (p : Probe d.Y) (N n : ℕ) (α B τ H : ℝ)
    (sees : Choices a U → EvaluationWindow a → Prop) : Prop :=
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
        Primitive (plan := plan) (k := k) (d := d) (F := F) w ℓ M g book pick N n p τ H sees

set_option maxHeartbeats 650000 in
omit [Arena.Facts] in
theorem encoded_of_data (w : Issued v t.width J A δ s room) (ready : Ready hgt d.plate plan)
    (pad : Protects v t.width J (δ/4) L) (ht : 0 ≤ τ)
    (small : s.factor * Fintype.card (V.J × Fin f.N) * τ ≤ δ/4)
    (reserve : large N v.recipe J n v.budget)
    (data : GateData (plan := plan) (k := k) (d := d) w p N n α B τ H sees) :
    Encoded (plan := plan) (k := k) (d := d) w p N n α B L H sees := by
  obtain ⟨field,build⟩ := data
  refine ⟨field, fun F hF => ?_⟩
  obtain ⟨ℓ,M,g,eq,dep,crew,budget,primitive⟩ := build F hF
  refine ⟨ℓ,M,g,eq,dep,budget.mono (fun z hz => ⟨crew z,hz⟩),?_⟩
  intro P book pick m hm x hx Y hy
  let c : PacketChoices (a i).leaf U := ⟨F,P,book,pick⟩
  obtain ⟨j,wick,hk,policy,laws,r,song,angle,Z,base,center,basic,reverb,sturdy,
    clear,test,disk⟩ := primitive P book pick m hm x hx Y hy
  let b := site c j wick hk
  refine ⟨j,b,policy,laws,r,song,angle,Z,τ,center,site_matches c j wick hk,?_,?_,
    clear,?_,small,disk,pad ready b r ⟨disk.holo,disk.caps⟩⟩
  · obtain ⟨_,_,wave⟩ := reverb 1 one_pos
    filter_upwards [sturdy] with z hz
    exact view_of_wave (wave z).wave (basic z) (hz.filter_mono b.free)
  · refine scaled_of_reverb (N := N) ?_ basic reverb
    intro z
    obtain ⟨recipe,width⟩ := w.sign hgt d.plate plan ready
    rw [← recipe] at reserve
    exact render_form (zero_lt_one.trans_le ready.one)
      (page_capacity ready.one (crew z)) reserve width
  · intro z
    have tip := (test z).tip (one_lt_two.trans_le b.large) w.t_pos ht
    simpa only [slotStudy_fee] using tip

def Measured (k : LogScale u) (t : Therm)
    (sees : Choices a U → EvaluationWindow a → Prop) (α : ℝ) : Prop :=
  ∀ f : HodgeBounds.Format, f.Valid α → ∀ H : ℝ, 0 < H →
  ∀ᶠ n : ℕ in atTop, ∀ δ : ℝ, 0 < δ →
  ∃ᶠ J : ℝ in atTop, ∃ A : ℝ, ∀ (v : Invoice V.RankI f.N) s room
    (w : Issued v t.width J A δ s room),
  ∀ τ : ℝ, 0 < τ →
  ∃ᶠ N : ℕ in atTop, ∃ B : ℝ, 0 < B ∧
    ∀ᶠ i in (u : Filter ι), ∀ d : Desc a i, d.Fits f (k.height i) →
    ∀ plan : Plan (a i).SectorChart f.N, Ready (k.height i) d.plate plan →
    ∀ p : Probe d.Y, GateData (k := k) (plan := plan) (d := d) w p N n α B τ H sees

theorem circuits_of_measurements (clip : Visor.Uniform) (h : Measured k t sees α) :
    Circuits k t sees α := by
  intro f valid H hH
  filter_upwards [h f valid H hH] with n outer
  intro δ hd
  refine ((outer δ hd).and_eventually (eventually_ge_atTop 0)).mono ?_
  rintro J ⟨⟨A,orders⟩,hj⟩
  refine ⟨A,?_⟩
  intro v s room w
  have he : 0 < δ/4 := by positivity
  obtain ⟨L,hL,pad⟩ := protects clip w.sign t.width_nonneg hj he
  obtain ⟨τ,hτ,tiny⟩ := tiny_tip (s.factor * Fintype.card (V.J × Fin f.N)) he
  refine ((orders v s room w τ hτ).and_eventually (eventually_large v.recipe J n v.budget)).mono ?_
  rintro N ⟨⟨B,hB,store⟩,reserve⟩
  refine ⟨L,B,hL,hB,?_⟩
  filter_upwards [store] with i hi
  intro d hd plan ready p
  exact encoded_of_data w ready pad hτ.le tiny reserve (hi d hd plan ready p)

end AbsoluteHodge.Bridge.K1
