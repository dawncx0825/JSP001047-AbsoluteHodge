module
public import Bridge.K1AllEars
import Bridge.K1Inputs

/-! An adversarial pair of survey windows suffices at each ministry.
The order is important. The two windows can depend on the entire ministry,
including choices on coordinates other than the one currently being tested. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.K1
open OAI.NumberTheory.Transcendence PeriodBounds HodgeBounds FourierGates Filter
open Schanuel ShiftedLattice MovingFlags VolumeComparison PriceSelection
open SchwarzBounds LimitStates MarkedSystems PP DiagramBounds
attribute [local instance] FieldComparison.CentroidCosts.holds JointSelection.of_prerequisites
  Arena.Facts.holds StateSpace.CoreLaw.holds FullBand.Core.holds ResidueTerms.Claims.holds stock
  OriginalSpaceLaws.holds flag_optics array_recovery
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 180000
variable [Digit] {V : Chapel} {Z : Type} {a : ℕ → Hour V Z}
    {u U : Ultrafilter ℕ} {k : LogScale u} {E : ArchCharts V} {α : ℝ}
    {big : ∀ i, 2 ≤ k.height i}

section Selection
variable {M : Type*} {r : M → EvaluationWindow a → Prop} {t : Therm}

def pairViews (x y : M → EvaluationWindow a) (m : M) (v : EvaluationWindow a) : Prop :=
  v = x m ∨ v = y m

theorem edged_of_pairs
    (h : ∀ x y : M → EvaluationWindow a, (∀ m, r m (x m)) → (∀ m, r m (y m)) →
      Edged k t α (pairViews x y)) : Edged k t α r := by
  classical
  intro D _ s valid
  by_contra no
  have bad (m : M) : ∃ x y, r m x ∧ r m y ∧
      ∃ d, ¬ EvaluationWindow.Match k t (s d) (tally k.height (s d)) x y := by
    by_contra none
    apply no
    refine ⟨m,?_⟩
    intro d x y hx hy
    by_contra miss
    exact none ⟨x,y,hx,hy,d,miss⟩
  choose x y hx hy fail using bad
  obtain ⟨m,ok⟩ := h x y hx hy s valid
  obtain ⟨d,miss⟩ := fail m
  exact miss (ok d (Or.inl rfl) (Or.inr rfl))

end Selection

def PairMeasured (k : LogScale u) (α : ℝ) (r : Choices a U → EvaluationWindow a → Prop) : Prop :=
  ∀ x y : Choices a U → EvaluationWindow a, (∀ m, r m (x m)) → (∀ m, r m (y m)) →
    Post.Measured k Therm.front (pairViews x y) α

theorem frame_of_pair_measured [Finite Z] (free : (U : Filter ℕ) ≤ atTop)
    (chosen : Digit.val = 2 ∨ Digit.val = 5)
    (h : PairMeasured k α (seesEar (k := k) (U := U) (a := a) big Therm.front E)) :
    Framed k Therm.front α (seesEar (k := k) (U := U) (a := a) big Therm.front E) := by
  apply framed_of_edged
  apply edged_of_pairs
  intro x y hx hy D _ s valid
  refine edged_of_measured (big := big) (E := E) free chosen ?_ (h x y hx hy) s valid
  rintro m v (rfl|rfl)
  · exact hx m
  · exact hy m

#print axioms edged_of_pairs
#print axioms frame_of_pair_measured
end AbsoluteHodge.Bridge.K1
