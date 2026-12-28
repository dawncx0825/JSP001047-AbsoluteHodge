module
public import Bridge.WeightedSlots
public import Bridge.MovingScreen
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

structure GradedMap (X : Screen W m) (Y : Screen W n) (A : Matrix n m ℤ) : Prop where
  weight : Weighted X.wt Y.wt A
  xf : Moves X.F
  xg : AlongWeight X.G X.wt
  yf : Moves Y.F
  yg : AlongWeight Y.G Y.wt
  forward : ∀ᶠ s in 𝓝 W.zero, Maps (X.F s) (Y.F s) (A.map cx)
  reference : ∀ᶠ s in 𝓝 W.zero, Maps (X.G s) (Y.G s) (A.map cx)
  action (g : W.Anchor) : A.map dy * (X.ρ g).val = (Y.ρ g).val * A.map dy

variable {i : Z} (p : ∀ j, Pick (b j).leaf i)

theorem GradedMap.arrow (k : LogScale S.U) (h : GradedMap X Y A)
    (cl : MarkedOrbitBranch.Clusters S.U b) :
    (X.score S b p).pack.Arrow k (Y.score S b p).pack (matrixGerm S.U (fun _ => A)) := by
  refine ⟨fun i j => k.log.sub_const (A i j),?_,?_⟩
  · exact h.weight.map' (constGerm S.U) (map_zero _)
  have t := close_picks p cl
  have f := fuse_maps (M := fun _ => A.map cx) (t.eventually h.forward)
  have g := fuse_maps (M := fun _ => A.map cx) (t.eventually h.reference)
  intro r
  fin_cases r
  · exact f
  · exact g
  · exact g

def RetractsW (X : Screen W m) (Y : Screen W n) (A : Matrix n m ℤ) : Prop :=
  (∃ B, Maps (Y.F W.zero) (X.F W.zero) B ∧ B * A.map cx = 1) ∧
  (∃ B, Maps (Y.G W.zero) (X.G W.zero) B ∧ Weighted Y.wt X.wt B ∧ B * A.map cx = 1)

theorem GradedMap.inj (k : LogScale S.U) (ξ : Splits) (h : GradedMap X Y A)
    (cl : MarkedOrbitBranch.Clusters S.U b) (split : RetractsW X Y A) :
    (X.score S b p).pack.Inj k ξ (Y.score S b p).pack (matrixGerm S.U (fun _ => A)) := by
  have t := close_picks p cl
  obtain ⟨P,hP,eP,gP⟩ := injective_slot k h.xf h.yf t (t.eventually h.forward) split.1
  obtain ⟨Q,hQ,eQ,wQ,gQ⟩ := injective_weighted_slot k h.xg h.yg t (h.weight.map' cx (map_zero _)) (t.eventually h.reference) split.2
  refine ⟨h.arrow p k cl,⟨Q,wQ,eQ⟩,?_⟩
  intro r
  change ∃ B, _ ∧ _ ∧ Thin k ξ r (turn k Y.wt X.wt B)
  fin_cases r
  · exact ⟨P,hP,eP,(Thin.of_sub gP).change (by decide) _ _⟩
  · exact ⟨Q,hQ,eQ,Thin.of_sub (turn_sub _ _ _ gQ wQ)⟩
  · exact ⟨Q,hQ,eQ,Thin.of_sub (turn_sub _ _ _ gQ wQ)⟩

def SplitsW (X : Screen W m) (Y : Screen W n) (A : Matrix n m ℤ) : Prop :=
  (∃ B, Maps (Y.F W.zero) (X.F W.zero) B ∧ A.map cx * B = 1) ∧
  (∃ B, Maps (Y.G W.zero) (X.G W.zero) B ∧ Weighted Y.wt X.wt B ∧ A.map cx * B = 1)

theorem GradedMap.onto (k : LogScale S.U) (ξ : Splits) (h : GradedMap X Y A)
    (cl : MarkedOrbitBranch.Clusters S.U b) (split : SplitsW X Y A) :
    (X.score S b p).pack.Onto k ξ (Y.score S b p).pack (matrixGerm S.U (fun _ => A)) := by
  have t := close_picks p cl
  obtain ⟨P,hP,eP,gP⟩ := surjective_slot k h.xf h.yf t (t.eventually h.forward) split.1
  obtain ⟨Q,hQ,eQ,wQ,gQ⟩ := surjective_weighted_slot k h.xg h.yg t (h.weight.map' cx (map_zero _)) (t.eventually h.reference) split.2
  refine ⟨h.arrow p k cl,⟨Q,wQ,eQ⟩,?_⟩
  intro r
  change ∃ B, _ ∧ _ ∧ Thin k ξ r (turn k Y.wt X.wt B)
  fin_cases r
  · exact ⟨P,hP,eP,(Thin.of_sub gP).change (by decide) _ _⟩
  · exact ⟨Q,hQ,eQ,Thin.of_sub (turn_sub _ _ _ gQ wQ)⟩
  · exact ⟨Q,hQ,eQ,Thin.of_sub (turn_sub _ _ _ gQ wQ)⟩

end AbsoluteHodge.Bridge.OrbitFrame
