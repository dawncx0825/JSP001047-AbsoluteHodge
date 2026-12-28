module
public import Bridge.OrbitAssembleRows

/-! Eventual arithmetic invariance for an arbitrary given trail, using
a shifted comparison for small certificates and the unshifted comparison
for the marked row. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.OrbitFrame
open Matrix Filter Isolate OrbitMinor Module
open OAI.NumberTheory.Transcendence MumfordTate.Spec Schanuel.MovingFlags
open PeriodBounds PeriodBounds.MarkedSystems PeriodBounds.FlagInterpolation
open PeriodBounds.SchwarzBounds PeriodBounds.LimitStates PeriodBounds.DigitWindows
open PeriodBounds.HodgeBounds PeriodBounds.ArithmeticOrbits PeriodBounds.ReturnBounds
attribute [local instance] binary

variable [Arena.Facts] {W : Hall} {σ ι : Type} [Fintype σ] [Fintype ι] {g : ι → W.A}
    {idx : σ → ι} {c : ℕ → Couple W g idx} {k : Stage} {γ α : ℝ}
    {n : Type} [Fintype n] [DecidableEq n] {v : n → ℤ}
    {G : Filtration (Option n)} {A : Pairing (Option n)} {X Y : Screen W (Option n)}

theorem fixed_trail (imp : ImpossiblePackets) (labels : ResidueLabelExistence)
    (ho : FullOrbitBound) (hy : FullComparisonData Y) (ht : UnitTwist Y.ρ X.ρ)
    (hg : A.Pure G) (hx : MarkedData X (mark v) G)
    (hu : ∀ a, (rationalAction X.ρ a).val *ᵥ Pi.single none 1 = Pi.single none 1)
    (trail : Trail c k γ α) :
    ∀ᶠ j in atTop, ∀ a ∈ arithmetic X.ρ (c j).pass,
      coords ℚ_[2] v ᵥ* a.val = coords ℚ_[2] v := by
  by_contra bad
  obtain ⟨q,hq,φ,B,hq',_,hφ,hb,hr⟩ := bad_frames ho Y hy X.ρ ht trail v hu bad
  exact exclude_rank imp labels hg hx trail hq' hφ hb hr

theorem fixed_anchor (imp : ImpossiblePackets) (labels : ResidueLabelExistence)
    (ho : FullOrbitBound) (hy : FullComparisonData Y) (ht : UnitTwist Y.ρ X.ρ)
    (hg : A.Pure G) (hx : MarkedData X (mark v) G)
    (hu : ∀ a, (rationalAction X.ρ a).val *ᵥ Pi.single none 1 = Pi.single none 1)
    (trail : Trail c k γ α) :
    ∀ᶠ j in atTop, ∀ a : (c j).Z.Anchor,
      coords ℚ_[2] v ᵥ* (rationalAction X.ρ (pullAnchor (c j).pass a)).val =
        coords ℚ_[2] v := by
  filter_upwards [fixed_trail imp labels ho hy ht hg hx hu trail] with j hj
  exact fun a => hj _ (reach_mem (c j).pass X.ρ a)

end AbsoluteHodge.Bridge.OrbitFrame
