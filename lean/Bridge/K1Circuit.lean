module
public import Bridge.K1Setup
public import Bridge.K1Boundary

/-! Check one diagram on an arithmetic gate circuit. The field-of-definition
data are fixed before choosing any thermal prices or embeddings. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.K1
open OAI.NumberTheory.Transcendence PeriodBounds HodgeBounds FourierGates Filter Topology
open Schanuel.ShiftedLattice Schanuel.Presentation Schanuel.MovingFlags VolumeComparison PriceSelection
open HodgeBounds.DiagramBounds Seating Arena SeedCompilation
open scoped Alphabet

variable [Digit] [OriginalSpaceLaws] [Arena.Facts] [FieldComparison.CentroidCosts]
    {I ι : Type} {U : Ultrafilter ℕ} {V : Chapel} {a : ι → Hour V I}
    {u : Ultrafilter ι} {k : LogScale u} {t : Therm}
    {sees : Choices a U → EvaluationWindow a → Prop}
    {α H L δ B : ℝ} {N n : ℕ} {f : HodgeBounds.Format}
    {i : ι} {d : Desc a i} {p : Probe d.Y}
    {plan : Plan (a i).SectorChart f.N} {v : Invoice V.RankI f.N}
    {s : SeedCompilation.Stage} {room : SeedCompilation.Room} {A J : ℝ}

local notation "hgt" => k.height i
local notation "dish" => v.order hgt d.plate plan

/-- Conditions on the primitive gates at one point and one packet.
The physical input can be taken in any equivalent presentation having
the same central probe distance. -/
def BoundaryInputs {F : PacketField (a i).leaf} {P : ExactCosts.Prices F.K}
    (_w : Issued v t.width J A δ s room)
    (ℓ : PrescribedBranch F.K) (M : ℕ → Reg ℕ)
    (g : ∀ z, (counter hgt M z).GateEvaluation (plan.inputsOf V.RankI) (Fleet Bool F.K))
    (book : Book P U) (pick : ∀ j, Pick (a i).leaf j)
    (N n : ℕ) (p : Probe d.Y) (L H : ℝ) (sees : Choices a U → EvaluationWindow a → Prop) : Prop :=
  let c : PacketChoices (a i).leaf U := ⟨F,P,book,pick⟩
  ∀ m : Choices a U, m i = c → ∀ x : EvaluationWindow a, sees m x →
  ∀ Y : ℂ → x.arch i d.Y,
    SpecAt t.width hgt (hgt ^ d.β) H (δ/16)
      (fun z θ => d.sample t.width (x.sings t k.height f.C i z θ)) Y →
    ∃ j : I, ∃ b : GateScale hgt, ∃ (_ : b.fuel.Policy)
      (_ : Fact (FlagTests.FlagTemplateLaws b.fuel.C)), ∃ r : b.fuel.SynchronizedShift b.fuel.A,
    ∃ (song : ℂ → ℝ → BlockStates V.RankI (a i).SectorChart b.fuel.A)
      (angle : Spin → ℝ) (Z : ℂ → b.fuel.A d.Y) (τ : ℝ),
      p.sought hgt n (Y 0) = p.sought hgt n (Z 0) ∧
      Matches b.pod (c.draw j) ∧
      (∀ᶠ z in atTop, (job ℓ g dish p J n z).View hgt z N b.pod (c.σ j)) ∧
      ScaledContinuity b ℓ (c.σ j) g dish p J n ∧
      (∀ θ, Clear s hgt d.plate.src (song (swirl (ℓ.S true) θ) (angle θ))) ∧
      (∀ z, Tip r.season.L
        (slotFee ℓ (c.σ j) g r (fun θ => song (swirl (ℓ.S true) θ) (angle θ)) J t.width room.t z)
        (room.t * A) τ) ∧
      s.factor * Fintype.card (V.J × Fin f.N) * τ ≤ δ/4 ∧
      SpecAt t.width hgt (ℓ.S true) H (δ/16) (fun z θ => d.sample t.width (song z θ)) Z ∧
      Shade r J (ℓ.S true) L (δ/4) Z

/-- The field, the local rational gates and their estimates can all be fixed
before choosing a book or an embedding. -/
def Encoded (w : Issued v t.width J A δ s room)
    (p : Probe d.Y) (N n : ℕ) (α B L H : ℝ)
    (sees : Choices a U → EvaluationWindow a → Prop) : Prop :=
  ∃ field : Finset qbar, ∀ F : PacketField (a i).leaf, F.Covers field →
      ∃ (ℓ : PrescribedBranch F.K) (M : ℕ → Reg ℕ)
        (g : ∀ z, (counter hgt M z).GateEvaluation (plan.inputsOf V.RankI) (Fleet Bool F.K)),
        ℓ.S true = hgt ^ d.β ∧ (∀ j, 0 < ℓ.S j) ∧
        (∀ᶠ z in atTop, Crew VolumeComparison.tick atTop hgt (signal hgt z) 1 (M z) ∧
          ∀ᶠ b in atTop, ∃ r : VolumeComparison.Puiseux.GrowthBudget F.K ℓ.e,
            (∀ x, r.Carries (g z x b)) ∧
            VolumeComparison.tick b * r.pit ℓ.S ≤ N * signal hgt z ∧
            1/hgt + r.delta (VolumeComparison.tick b) (signal hgt z) ℓ.S ≤
              B * (a i).leaf.δ * hgt ^ α / hgt ^ d.β) ∧
        ∀ (P : ExactCosts.Prices F.K) (book : Book P U) pick,
          BoundaryInputs (plan := plan) (k := k) (d := d) (F := F) w ℓ M g book pick N n p L H sees

set_option maxHeartbeats 1200000 in
theorem prepared_of_circuit (w : Issued v t.width J A δ s room)
    (hd : 0 < δ) (hj : 0 ≤ J) (ht : 0 ≤ t.width)
    (ready : Ready hgt d.plate plan)
    (inner : hgt ^ d.β ≤ H * hgt)
    (reserve : large N v.recipe J n v.budget)
    (data : Encoded (k := k) (plan := plan) (d := d) w p N n α B L H sees) :
    Prepared k t sees α f H L δ (δ/16) B N n i d p := by
  obtain ⟨field,encode⟩ := data
  refine ⟨field,fun F hF P _ => ?_⟩
  obtain ⟨ℓ,M,g,eq,depth,shape,boundary⟩ := encode F hF
  refine ⟨job ℓ g dish p J n,?_,?_⟩
  · filter_upwards [shape] with z hz
    exact ⟨eq,_,le_rfl,setup w.sign ready hz.1 reserve depth hz.2⟩
  intro book pick c m hm x hx Y hy
  obtain ⟨j,b,pol,fl,r,song,angle,Z,τ,center,matchPrice,view,scaled,clear,tip,tiny,disk,shade⟩ :=
    boundary P book pick m hm x hx Y hy
  have within : ℓ.S true ≤ H * hgt := eq.trans_le inner
  have seen := seen_of_boundary matchPrice view w hd hj ht (Nat.cast_nonneg n)
    (depth true).le ready within scaled song angle clear tip tiny disk shade
  filter_upwards [seen] with z hz
  exact ⟨j,center.symm ▸ hz⟩

end AbsoluteHodge.Bridge.K1
