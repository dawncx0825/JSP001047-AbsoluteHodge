module
public import Bridge.MovingSlots
public import Bridge.ScreenPPSequence

/-! Integral diagrams of moving screens. Only the central splittings need
to be supplied. No choice of inverse is needed at a conjugate mark. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.OrbitFrame
open Matrix Filter
open scoped Topology
open OAI.NumberTheory.Transcendence Schanuel.MovingFlags
open PeriodBounds PeriodBounds.MarkedSystems PeriodBounds.FlagInterpolation
open SchwarzBounds DigitWindows LimitStates HodgeBounds PP
variable [Digit] {n m : Type} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]
    {W : Hall} {S : Scale ℕ} {Z : Type} {b : ℕ → MarkedOrbitBranch W Z}
    {X : Screen W m} {Y : Screen W n}
    {A : Matrix n m ℤ}

local notation "cx" => Int.castRingHom ℂ
local notation "dy" => Int.castRingHom ℤ_[Digit.val]

structure Carries (X : Screen W m) (Y : Screen W n) (A : Matrix n m ℤ) : Prop where
  source : X.wt = 0
  target : Y.wt = 0
  xf : Moves X.F
  xg : Moves X.G
  yf : Moves Y.F
  yg : Moves Y.G
  forward : ∀ᶠ s in 𝓝 W.zero, Maps (X.F s) (Y.F s) (A.map cx)
  reference : ∀ᶠ s in 𝓝 W.zero, Maps (X.G s) (Y.G s) (A.map cx)
  action (g : W.Anchor) : A.map dy * (X.ρ g).val = (Y.ρ g).val * A.map dy

variable {i : Z} (p : ∀ j, Pick (b j).leaf i)

omit [Digit] in
theorem close_picks (cl : MarkedOrbitBranch.Clusters S.U b) :
    Tendsto (fun j => (b j).plays (p j)) S.U (𝓝 W.zero) :=
  fun _ h => (cl _ h).mono fun j ok => ok (p j)

theorem Carries.align (h : Carries X Y A) :
    Aligns (fun _ => A) (fun _ => A.map dy) (X.score S b p) (Y.score S b p) :=
  fun j => h.action ((b j).jump (p j))

theorem Carries.arrow (k : LogScale S.U) (h : Carries X Y A)
    (cl : MarkedOrbitBranch.Clusters S.U b) :
    (X.score S b p).pack.Arrow k (Y.score S b p).pack (matrixGerm S.U (fun _ => A)) := by
  refine ⟨fun i j => k.log.sub_const (A i j),?_,?_⟩
  · change Weighted X.wt Y.wt _
    rw [h.source,h.target]
    exact weight_zero _
  have t := close_picks p cl
  have f := fuse_maps (M := fun _ => A.map cx) (t.eventually h.forward)
  have g := fuse_maps (M := fun _ => A.map cx) (t.eventually h.reference)
  intro r
  fin_cases r
  · exact f
  · exact g
  · exact g

def Retracts (X : Screen W m) (Y : Screen W n) (A : Matrix n m ℤ) : Prop :=
  (∃ B, Maps (Y.F W.zero) (X.F W.zero) B ∧ B * A.map cx = 1) ∧
  (∃ B, Maps (Y.G W.zero) (X.G W.zero) B ∧ B * A.map cx = 1)

theorem Carries.inj (k : LogScale S.U) (ξ : Splits) (h : Carries X Y A)
    (cl : MarkedOrbitBranch.Clusters S.U b) (split : Retracts X Y A) :
    (X.score S b p).pack.Inj k ξ (Y.score S b p).pack (matrixGerm S.U (fun _ => A)) := by
  have t := close_picks p cl
  obtain ⟨P,hP,eP,gP⟩ := injective_slot k h.xf h.yf t (t.eventually h.forward) split.1
  obtain ⟨Q,hQ,eQ,gQ⟩ := injective_slot k h.xg h.yg t (t.eventually h.reference) split.2
  refine ⟨h.arrow p k cl,⟨P,?_,eP⟩,?_⟩
  · change Weighted Y.wt X.wt _
    rw [h.source,h.target]
    exact weight_zero _
  intro r
  change ∃ B, _ ∧ _ ∧ Thin k ξ r (turn k Y.wt X.wt B)
  rw [h.source,h.target]
  simp only [turn_zero]
  fin_cases r
  · exact ⟨P,hP,eP,Thin.of_sub gP⟩
  · exact ⟨Q,hQ,eQ,Thin.of_sub gQ⟩
  · exact ⟨Q,hQ,eQ,Thin.of_sub gQ⟩

def SplitsOnto (X : Screen W m) (Y : Screen W n) (A : Matrix n m ℤ) : Prop :=
  (∃ B, Maps (Y.F W.zero) (X.F W.zero) B ∧ A.map cx * B = 1) ∧
  (∃ B, Maps (Y.G W.zero) (X.G W.zero) B ∧ A.map cx * B = 1)

theorem Carries.onto (k : LogScale S.U) (ξ : Splits) (h : Carries X Y A)
    (cl : MarkedOrbitBranch.Clusters S.U b) (split : SplitsOnto X Y A) :
    (X.score S b p).pack.Onto k ξ (Y.score S b p).pack (matrixGerm S.U (fun _ => A)) := by
  have t := close_picks p cl
  obtain ⟨P,hP,eP,gP⟩ := surjective_slot k h.xf h.yf t (t.eventually h.forward) split.1
  obtain ⟨Q,hQ,eQ,gQ⟩ := surjective_slot k h.xg h.yg t (t.eventually h.reference) split.2
  refine ⟨h.arrow p k cl,⟨P,?_,eP⟩,?_⟩
  · change Weighted Y.wt X.wt _
    rw [h.source,h.target]
    exact weight_zero _
  intro r
  change ∃ B, _ ∧ _ ∧ Thin k ξ r (turn k Y.wt X.wt B)
  rw [h.source,h.target]
  simp only [turn_zero]
  fin_cases r
  · exact ⟨P,hP,eP,Thin.of_sub gP⟩
  · exact ⟨Q,hQ,eQ,Thin.of_sub gQ⟩
  · exact ⟨Q,hQ,eQ,Thin.of_sub gQ⟩

end AbsoluteHodge.Bridge.OrbitFrame
