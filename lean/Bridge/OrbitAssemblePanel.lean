module
public import Bridge.OrbitAssembleFixed
public import Bridge.ScreenPanel

/-! The marked, untwisted screen of a sound panel. Its active tape is
constant in de Rham coordinates. Only at the anchor is it required to
coincide with the prescribed Betti hyperplane. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.OrbitFrame
open Matrix Filter Isolate OrbitMinor
open OAI.NumberTheory.Transcendence MumfordTate.Spec
open PeriodBounds PeriodBounds.MarkedSystems PeriodBounds.FlagInterpolation
open PeriodBounds.SchwarzBounds PeriodBounds.ArithmeticOrbits PeriodBounds.ReturnBounds
attribute [local instance] binary

variable {W : Hall} {n : Type} [Fintype n] [DecidableEq n] {Y : Panel 2 W n}

def deRhamTape (Y : Panel 2 W n) (e : n → ℤ) : Tape ℂ n :=
  FlagInterpolation.push (Y.P W.zero)⁻¹.val (active e)

def markedScreen (int : Y.toArithmeticSystem.Integral) (e : n → ℤ) : Screen W n where
  wt := 0
  F s := FlagInterpolation.push (Y.P s).val (deRhamTape Y e)
  G s := (Y.fiber s).F
  ρ := int.onAnchorZ

theorem marked_at_zero (int : Y.toArithmeticSystem.Integral) (e : n → ℤ) :
    (markedScreen int e).F W.zero = active e := by
  change FlagInterpolation.push (Y.P W.zero).val
    (FlagInterpolation.push (Y.P W.zero)⁻¹.val (active e)) = _
  rw [← FlagInterpolation.push_mul,Units.mul_inv,FlagInterpolation.push_one]

theorem marked_fits (int : Y.toArithmeticSystem.Integral) (hy : Y.Sound) (e : n → ℤ) :
    ∀ᶠ N in atTop, (markedScreen int e).Fits N := by
  filter_upwards [PanelScreen.screen_fits int 0 hy,eventually_ge_atTop 1] with N hn hN
  filter_upwards [hn] with s hs
  have h0 : Fits N (active e) := (step_fits _).mono hN
  exact ⟨(h0.push (Y.P W.zero)⁻¹.isUnit).push (Y.P s).isUnit,hs.2⟩

variable [Arena.Facts]

theorem marked_data (int : Y.toArithmeticSystem.Integral) (hy : Y.Sound) {e : n → ℤ}
    (h1 : ∀ x ∈ (Y.fiber W.zero).F 1, (fun a => (e a : ℂ)) ⬝ᵥ x = 0)
    (hc : ∃ᶠ N in atTop, PositiveAt (markedScreen int e) N) :
    MarkedData (markedScreen int e) e (Y.fiber W.zero).F :=
  ⟨int.continuous_onAnchorZ,rfl,marked_at_zero int e,rfl,Moves.period hy _,Moves.hodge hy,
    h1,(hc.and_eventually (marked_fits int hy e)).mono fun _ h => h.symm⟩

variable {σ ι I : Type} [Fintype σ] [Fintype ι] [Fintype I] [DecidableEq I] {g : ι → W.A}
    {idx : σ → ι} {c : ℕ → Couple W g idx} {k : Stage} {γ α : ℝ}
    {M : Panel 2 W (Option I)} {A : Pairing (Option I)} {v : I → ℤ}
    {Z : Screen W (Option I)}

theorem fixed_gamma (imp : ImpossiblePackets) (labels : ResidueLabelExistence)
    (ho : FullOrbitBound) (hz : FullComparisonData Z)
    (int : M.toArithmeticSystem.Integral) (ht : UnitTwist Z.ρ int.onAnchorZ)
    (hm : M.Sound) (hg : A.Pure (M.fiber W.zero).F)
    (h1 : ∀ x ∈ (M.fiber W.zero).F 1, (fun a => (mark v a : ℂ)) ⬝ᵥ x = 0)
    (hc : ∃ᶠ N in atTop, PositiveAt (markedScreen int (mark v)) N)
    (hu : ∀ a, (M.onAnchor a).val *ᵥ Pi.single none 1 = Pi.single none 1)
    (trail : Trail c k γ α) :
    ∀ᶠ j in atTop, ∀ a ∈ Gamma M.toArithmeticSystem (c j).pass,
      coords ℚ_[2] v ᵥ* a.val = coords ℚ_[2] v := by
  have he (a) : (rationalAction int.onAnchorZ a).val *ᵥ Pi.single none 1 = Pi.single none 1 := by
    rw [rationalAction,int.up_onAnchorZ]
    exact hu a
  have h := fixed_trail imp labels ho hz ht hg (marked_data int hm h1 hc) he trail
  change ∀ᶠ j in atTop, ∀ a ∈ arithmetic int.onAnchorZ (c j).pass,
    coords ℚ_[2] v ᵥ* a.val = coords ℚ_[2] v at h
  simpa only [arithmetic_onAnchorZ] using h

end AbsoluteHodge.Bridge.OrbitFrame
