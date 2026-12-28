module
public import Bridge.K1Root
public import Bridge.K1Casts
public import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.Jet.Continuity
public import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.ModeEstimates.Drive
import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.PuiseuxBounds.Stock
import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.Jet.LoopCalibration
import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.Jet.UniformContinuity
import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.Jet.TaylorVariationProof
import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.Jet.VerticalDerivative

/-! Realize the gates in a recovery plan as the corresponding single
winding layouts. The root extension theorem supplies the continuity
certificate for every such arithmetic construction. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.K1
open OAI.NumberTheory.Transcendence PeriodBounds HodgeBounds FourierGates Filter
open Schanuel.Presentation VolumeComparison HodgeBounds.DiagramBounds Seating CompositeHeights
open scoped Alphabet

theorem sounding : Jet.Sounding :=
  Jet.Sounding.of_prerequisites (Jet.Ripple.of_prerequisites (Jet.Swell.of_prerequisites
    (Jet.Clarity.of_prerequisites (Jet.Seam.of_prerequisites
      Jet.Thin.of_prerequisites (PuiseuxBounds.Principle.of_prerequisites root_law)))))

variable [Digit] {V : Chapel} {I : Type} {a : Hour V I} {N : ℕ}

abbrev windings (plan : Plan a.SectorChart N) :
    ∀ z : V.J × Fin N, WindingLayout (V.oneBlock z.1) a :=
  fun z => WindingLayout.single z.1 (plan.bin z).r (plan.bin z).g

def seatCount (V : Chapel) (N : ℕ) := max N (Fintype.card V.J * N)

lemma lineup {plan : Plan a.SectorChart N} {k : ℝ} (large : 2 ≤ k) (fit : plan.Fits k) :
    Lineup k (seatCount V N) (windings plan) where
  length := by
    rw [Nat.card_eq_fintype_card,Fintype.card_prod,Fintype.card_fin]
    exact le_max_right ..
  key _ := fun _ _ _ => Subsingleton.elim _ _
  band z := (fit z).trans (mul_le_mul_of_nonneg_right
    (Nat.cast_le.mpr (le_max_left N (Fintype.card V.J * N)))
    (Real.log_nonneg (one_le_two.trans large)))

variable {plan : Plan a.SectorChart N} {t : Tent V} (q : ArithmeticGates t (windings plan))
    {K : Type} [Field K] (φ : K →+* qbar) (k η : ℝ)

abbrev rowModes (k η : ℝ) (n : ℕ) := ModeEstimates.modes k η n Nat.succ

abbrev evaluate (n : ℕ) :
    (counter k (rowModes k η) n).GateEvaluation (plan.inputsOf V.RankI) (Fleet Bool K) :=
  fun z => (q.loopData z).fleet φ k η n Nat.succ

lemma basic_gate (n : ℕ) (z : V.J × Fin N) :
    q.Basic φ k η n _ (evaluate q φ k η n z) := .title z

omit [Digit] in
lemma crew_gate (large : 2 ≤ k) (n : ℕ) :
    Crew VolumeComparison.tick atTop k (signal k n) 1 (rowModes k η n) :=
  ModeEstimates.crew_modes large η n

variable [NumberField K] [OperatorBounds]
    {φ k η} {N' D : ℕ} {budget : ℝ} {fixed : FixedList}

theorem reverb_gate (large : 2 ≤ k) (hη : 0 < η)
    (acct : Accounts t a k (seatCount V N) N' budget fixed) (norm : t.normalize = true)
    (fit : plan.Fits k) (he : q.e = bandRoot V k (seatCount V N))
    (ready : ∀ j, (windings plan j).Ready (q.loopData j).kits t.normalize)
    {i : I} {p : a.Choice i} (hp : a.TunedIn p t.g)
    {S : Bool → ℝ} (hs : Real.exp (-S true) < t.rs) (hz : Real.exp (-S false) < t.rw)
    (c : GateScale k) {M : ℕ} {X : ℝ} (r : q.Receipt φ M X) :
    ∀ ε : ℝ, 0 < ε → ∃ ρ > (0 : ℝ), ∀ n, Jet.Reverb D ε ρ (signal k n)
      (r.branchAt S) (p.σ.comp φ) c.pod (q.Basic φ k η n) := by
  intro ε hε
  obtain ⟨ρ,hρ,bound⟩ := sounding.sound (one_lt_two.trans_le large) hη acct norm
    (lineup large fit) q he ready hp hs hz D hε
  exact ⟨ρ,hρ,fun n => bound r (r.branchAt S) rfl rfl n c.pod c.tick c.free⟩

end AbsoluteHodge.Bridge.K1
