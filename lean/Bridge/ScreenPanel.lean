module
public import Bridge.ScreenDirect
public import OAI.NumberTheory.Transcendence.PeriodBounds.ArithmeticOrbits.TwoOrbits
public import OAI.NumberTheory.Transcendence.PeriodBounds.ArithmeticOrbits.ActionPullback
public import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.PeriodSystem
import Mathlib.LinearAlgebra.Trace

/-! The dyadic screen of an integral Hodge panel. A sound period frame controls
the range of the filtrations even for panels that are not geometric generators. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.PanelScreen
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.PeriodBounds
open MarkedSystems ArithmeticOrbits SchwarzBounds Filter _root_.Topology
-- Rank argument adapted from OpenAI/math 25d68c0, MarkedSystems/HorizontalFlags.lean.
open Groups Matrix Module

variable {p : ℕ} [Fact p.Prime] {H : Hall} {n : Type} [DecidableEq n] [Fintype n]

-- Cf the Hodge number arguments for iterated periods.
section

variable {A : Type} [CommRing A] {r : Matrix n n A} (h : IsIdempotentElem r)
  {F : Type} [Field F]

include h

lemma fiber_trace (x : A →+* F) :
    x r.trace = ((r.map x).rank : F) := by
  rw [AddMonoidHom.map_trace, ← trace_toLin'_eq]
  have m : IsIdempotentElem (r.map x).toLin' :=
    (h.map x.mapMatrix).map Matrix.toLinAlgEquiv'
  exact ((LinearMap.isProj_range_iff_isIdempotentElem _).mpr m).trace

variable [IsDomain A] [Algebra ℚ A]

lemma fiber_rank (x : A →+* F) :
    (r.map x).rank = (r.map (algebraMap A (FractionRing A))).rank := by
  have : CharZero F := charZero_of_injective_ringHom (x.comp (algebraMap ℚ A)).injective
  apply Nat.cast_injective (R := F)
  rw [← fiber_trace h x, ← map_natCast x]
  congr 1
  apply IsFractionRing.injective A (FractionRing A)
  rw [fiber_trace h, map_natCast]

end
variable {X : Panel p H n} {i : ℤ} {r : Matrix n n H.A}

lemma projector_rank (h : X.Projector i r) {F : Type} [Field F]
    (x : H.A →+* F) (s : H.Mark) :
    (r.map x).rank = finrank ℂ ((X.fiber s).F i) := by
  rw [fiber_rank h.idem, ← fiber_rank h.idem (H.eval s), h.flag]
  symm
  exact rank_mul_eq_right_of_isUnit_det (X.P s).val _
    ((isUnit_iff_isUnit_det _).mp (X.P s).isUnit)

lemma rank_F (h : X.Sound) (i) (s t : H.Mark) :
    finrank ℂ ((X.fiber s).F i) = finrank ℂ ((X.fiber t).F i) :=
  (h.alg i).elim fun _ hr => (projector_rank hr (H.eval s) s).symm.trans (projector_rank hr (H.eval s) t)
attribute [local instance] binary

variable {Y : Panel 2 H n} (int : Y.toArithmeticSystem.Integral) (wt : n → ℤ)

def screen : Screen H n where
  wt := wt
  F x := (Y.fiber x).F
  G x := (Y.fiber x).F
  ρ := int.onAnchorZ

theorem screen_fits (h : Y.Sound) : ∀ᶠ N in atTop, (screen int wt).Fits N := by
  obtain ⟨a,ha⟩ := (Y.fiber H.zero).opposed.topF
  obtain ⟨b,hb⟩ := (Y.fiber H.zero).opposed.botF
  refine (eventually_ge_atTop (a.natAbs + b.natAbs)).mono ?_
  intro N hN
  refine Eventually.of_forall fun x => ?_
  have ha' : (Y.fiber x).F a = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    rw [rank_F h a x H.zero, ha, finrank_top]
  have hb' : (Y.fiber x).F b = ⊥ := by
    rw [← Submodule.finrank_eq_zero, rank_F h b x H.zero, Submodule.finrank_eq_zero, hb]
  have anti := (Y.fiber x).opposed.antiF
  have fit : FlagInterpolation.Fits N (Y.fiber x).F :=
    ⟨anti, top_unique (ha' ▸ anti (show -(N:ℤ) ≤ a by omega)),
      bot_unique (hb' ▸ anti (show b ≤ (N:ℤ) + 1 by omega))⟩
  exact ⟨fit,fit⟩

theorem screen_effective (h : Y.Sound) (eff : (Y.fiber H.zero).F 0 = ⊤) :
    ∀ᶠ x in 𝓝 H.zero, (screen int wt).F x 0 = ⊤ ∧ (screen int wt).G x = (screen int wt).F x := by
  refine Eventually.of_forall fun x => ⟨?_,rfl⟩
  change (Y.fiber x).F 0 = ⊤
  apply Submodule.eq_top_of_finrank_eq
  rw [rank_F h 0 x H.zero, eff, finrank_top]

theorem screen_arithmetic {Z : Hall} (f : Pass Z H) :
    arithmetic (screen int wt).ρ f = Gamma Y.toArithmeticSystem f :=
  arithmetic_onAnchorZ f int

variable [Arena.Facts]

theorem screen_full (h : Y.Sound) (eff : (Y.fiber H.zero).F 0 = ⊤)
    (u : Ultrafilter ℕ) (hu : (u : Filter ℕ) ≤ atTop)
    (η : ℝ → ℝ) (cmp : ∀ᶠ N in atTop, FullAt u False η (fun _ : Unit => screen int wt) N) :
    FullComparisonData (screen int wt) :=
  ⟨int.continuous_onAnchorZ, screen_fits int wt h, screen_effective int wt h eff, u,hu,η,cmp⟩

theorem screen_two (h : Y.Sound) (eff : (Y.fiber H.zero).F 0 = ⊤)
    (cmp : ∃ᶠ N in atTop, ∃ α lo hi, Window α lo hi ∧
      ∃ η, DoubleComparisonAt η (fun _ : Unit => screen int wt) N Bool α lo hi) :
    TwoSidedComparisonData (screen int wt) :=
  ⟨int.continuous_onAnchorZ, screen_fits int wt h, screen_effective int wt h eff,cmp⟩

end AbsoluteHodge.Bridge.PanelScreen
