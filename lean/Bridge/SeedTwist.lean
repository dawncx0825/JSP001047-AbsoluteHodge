module
public import Bridge.SeedOrbit
public import OAI.NumberTheory.Transcendence.PeriodBounds.ArithmeticOrbits.ActionPullback

/-! A scalar unit twist of the entire marked representation preserves the
certificate conclusion. The unit vector is fixed only after untwisting. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge
open Filter Matrix OAI.NumberTheory.Transcendence AbsoluteHodge.Isolate
open PeriodBounds PeriodBounds.ReturnBounds PeriodBounds.MarkedSystems
open PeriodBounds.ArithmeticOrbits PeriodBounds.SchwarzBounds MumfordTate.Spec
attribute [local instance] binary
variable {W : Hall} {σ ι : Type} [Fintype σ] [Fintype ι] {g : ι → W.A}
    {idx : σ → ι} {c : ℕ → Couple W g idx} {k : Stage} {γ α : ℝ}
    {I : Type} [Fintype I] [DecidableEq I]

def rationalAction (ρ : W.Anchor →* GL I ℤ_[2]) (a : W.Anchor) : GL I ℚ_[2] :=
  GeneralLinearGroup.map (algebraMap ℤ_[2] ℚ_[2]) (ρ a)

def UnitTwist (τ ρ : W.Anchor →* GL I ℤ_[2]) : Prop :=
  ∀ a, ∃ t : ℚ_[2], ‖t‖ = 1 ∧
    (rationalAction ρ a).val = t • (rationalAction τ a).val

theorem twist_link {τ ρ : W.Anchor →* GL I ℤ_[2]} (ht : UnitTwist τ ρ)
    (Z : ℕ → Hall) (f : ∀ n, Pass (Z n) W) :
    Linked atTop false (fun n => arithmetic τ (f n)) (fun n => arithmetic ρ (f n)) := by
  refine ⟨1,1,mul_one _,mul_one _,?_⟩
  apply Eventually.of_forall
  intro n
  dsimp only
  rw [Matrix.map_one _ (by simp) (by simp)]
  constructor
  · intro u hu
    obtain ⟨a,rfl⟩ := (mem_arithmetic _ _).mp hu
    obtain ⟨t,ht',he⟩ := ht (pullAnchor (f n) a)
    refine ⟨_,reach_mem (f n) ρ a,t,ht',?_⟩
    rw [one_mul,mul_one]; exact he
  · intro u hu
    obtain ⟨a,rfl⟩ := (mem_arithmetic _ _).mp hu
    obtain ⟨t,ht',he⟩ := ht (pullAnchor (f n) a)
    refine ⟨_,reach_mem (f n) τ a,t,ht',?_⟩
    rw [one_mul,mul_one]; exact he

theorem untwisted_cert (ho : FullOrbitBound) [Arena.Facts]
    (Y : Screen W I) (hY : FullComparisonData Y)
    (ρ : W.Anchor →* GL I ℤ_[2]) (ht : UnitTwist Y.ρ ρ) (h : Trail c k γ α) :
    MatrixCert atTop k.k (fun n => arithmetic ρ (c n).pass) :=
  (orbit_coarse ho Y hY h).linked _ (fun _ => integral_arithmetic _ _)
    (twist_link ht (fun n => (c n).Z) (fun n => (c n).pass))

theorem arithmetic_unit {ρ : W.Anchor →* GL (Option I) ℤ_[2]}
    (hu : ∀ a, (rationalAction ρ a).val *ᵥ Pi.single none 1 = Pi.single none 1)
    {Z : Hall} (f : Pass Z W) : PreservesUnit (arithmetic ρ f) := by
  intro u h
  obtain ⟨a,rfl⟩ := (mem_arithmetic _ _).mp h
  exact hu (pullAnchor f a)

end AbsoluteHodge.Bridge
