module
public import Bridge.K1Jet
public import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.ModeEstimates.RatesProof
import OAI.NumberTheory.Transcendence.VolumeComparison.Concentration.OffsetBound

/-! Uniform budgets on the measured branches. One receipt buys every
label of every winding layout at the given mode count. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.K1
open OAI.NumberTheory.Transcendence PeriodBounds HodgeBounds FourierGates Filter
open Schanuel.Presentation VolumeComparison HodgeBounds.DiagramBounds Seating CompositeHeights
open scoped Alphabet

theorem stave : Stave :=
  let := Concentration.offsetBound_holds
  modeRates_holds

variable [Digit] {V : Chapel} {I : Type} {a : Hour V I} {N M D : ℕ}
    {plan : Plan a.SectorChart N} {t : Tent V} {q : ArithmeticGates t (windings plan)}
    {K : Type} [Field K] [NumberField K] {φ : K →+* qbar} {k η X : ℝ}
    {S : Bool → ℝ} (r : q.Receipt φ M X)

lemma sale_carries (n i : ℕ) (z : V.J × Fin N) {E : Bool → ℕ+} (he : E = CompositeHeights.mesh q.e) :
    (r.sale k η n E i).Carries (evaluate q φ k η n z i) := by
  subst E
  exact (r.split z).price (pageLen Nat.succ n) i (ModeEstimates.count k η n Nat.succ i)

theorem prices_gate (hf : ModeEstimates.Fit k η S D) (hs : 0 < S true)
    {B : ℝ} {L : ℕ} (fee : ModeEstimates.fee t D M ≤ L)
    (cost : (ModeEstimates.fee t D M : ℝ) * (X / S true) ≤ B) :
    ∀ᶠ n in atTop, ∀ᶠ i in atTop, ∃ s : VolumeComparison.Puiseux.GrowthBudget K (r.branchAt S).e,
      (∀ z, s.Carries (evaluate q φ k η n z i)) ∧
      VolumeComparison.tick i * s.pit S ≤ L * signal k n ∧
      1/k + s.delta (VolumeComparison.tick i) (signal k n) S ≤ B := by
  let := stave
  refine Eventually.of_forall fun n => ?_
  have he : (r.branchAt S).e = CompositeHeights.mesh q.e := (r.branchAt S).e_eq_mesh
  filter_upwards [Stave.rates r hf hs n he] with i hi
  exact ⟨_, fun z => sale_carries r n i z he, hi.pit.trans
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr fee) (signal_pos hf.k_gt n).le),
    hi.total.trans cost⟩

end AbsoluteHodge.Bridge.K1
