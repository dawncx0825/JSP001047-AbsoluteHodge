module
public import Bridge.K1MeanBudget
import Bridge.K1Origin
public import Bridge.K1AnnularRMS
import OAI.NumberTheory.Transcendence.VolumeComparison.GateCompiler.PacketBounds
import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.Jet.CircleTransport

@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.K1
open OAI.NumberTheory.Transcendence PeriodBounds HodgeBounds FourierGates Filter
open Schanuel.Circuit Schanuel.Presentation VolumeComparison Puiseux
open HodgeBounds.DiagramBounds Seating AnnularComparison ModeEstimates CompositeHeights
open OAI.Analysis.Harmonic MeasureTheory
open scoped Alphabet OAI.Analysis.Harmonic
open Schanuel.ShiftedLattice Schanuel.MovingFlags PriceSelection Arena SeedCompilation PP LimitStates
attribute [local instance] FullBand.Core.holds Arena.Facts.holds StateSpace.CoreLaw.holds FieldComparison.CentroidCosts.holds GlobalRecentering.holds
attribute [local instance] OriginalSpaceLaws.holds gate_primed stave
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 210000

variable {K : Type} [Field K] {ℓ : PrescribedBranch K} {σ : K →+* ℂ}
    {k δ J T η : ℝ} {c : GateScale k} {θ : Spin}

variable [Digit] {V : Chapel} {I : Type} {a : Hour V I} {N M D : ℕ}
    {plan : Plan a.SectorChart N} {t : Tent V} {q : ArithmeticGates t (windings plan)}
    [NumberField K] {φ : K →+* qbar} {S : Bool → ℝ} {X : ℝ} (r : q.Receipt φ M X)
    {j : I} {p : a.Choice j} {z : V.J × Fin N} {n : ℕ}

variable [c.fuel.Policy] [Fact (FlagTests.FlagTemplateLaws c.fuel.C)]
    (song : Spin → BlockStates V.RankI a.SectorChart c.fuel.A)
local notation "trial" => slotStudy (r.branchAt S) (p.σ.comp φ) (evaluate q φ k η) c.fuel.ink song J T z

def billError (t : Tent V) (D M : ℕ) (J T k η : ℝ) (y : V.J) : ℝ :=
  ModeEstimates.fee t D M * η + (J+T) *
    idealFrac (Nat.card (AllReal (V.oneBlock y).rank)) (t.peak (V.oneBlock y)) k

theorem haar_slot (hp : a.TunedIn p t.g) (ha : a.Acts p t.g)
    (hj : 0 ≤ J) (ht : 0 ≤ T) (hd : Depth t S) (hf : ModeEstimates.Fit k η S D)
    (fit : plan.Fits k) (hs : Real.exp (-S true) < t.rs)
    (small : Real.exp (-S false) / t.c ≤ 1/2) (v : t.Eye) {h : ℝ}
    (budget : meanCost (panelAmp V.RankI N J T) (surcharge t.c t.c' (S false))
      (billError t D M J T k η z.1) ≤ h) :
    ∀ᶠ n in atTop, ∀ x : Circle,
    let b := hd.annulusPair v q.e
    ∃ (C : Console c.fuel ((windings plan z).stageAx c.fuel k η n)) (u : C.Valid b),
      C.A = ModeEstimates.rad 1 M k η n ∧ C.Exact ∧ C.Aimed b ∧ C.Stable b ∧
      ((∀ l, Continuous (fun w => u.phase (fun _ => w) l)) → ShellCalls u →
        2 * ((trial).amp n)^2 ≤
          (∫ w, ((trial).diag n (DiagramBounds.pair x w))^2 ∂circleMeasure) + h) := by
  have hz := hd.w.trans (t.c_lt.trans t.c'_rw)
  filter_upwards [cheap_gate r hf hd hs hz hp le_rfl] with n cheap x
  intro b
  obtain ⟨C,u,hA,he,aim,stable,run⟩ := annular_slot (c:=c) r song hp ha hj ht hd hf hs v x
    (cheap.mono fun _ hi => hi z)
  refine ⟨C,u,hA,he,aim,stable,?_⟩
  intro cont test
  have lower := run _ (by constructor; simp : IsFiniteMeasure
    (ENNReal.ofReal (inflation b) • circleMeasure)) cont (shell_calls u stable small cont test)
  rw [integral_smul_measure,ENNReal.toReal_ofReal (inflation_pos b).le,smul_eq_mul,
    inflation_eq,add_assoc] at lower
  have he0 : 0 ≤ billError t D M J T k η z.1 :=
    add_nonneg (mul_nonneg (Nat.cast_nonneg _) hf.pos.le)
      (mul_nonneg (add_nonneg hj ht) (idealFrac_nonneg ..))
  have hA' : (trial).amp n ≤ panelAmp V.RankI N J T :=
    amp_bound (c:=c) (g:=evaluate q φ k η) (song:=song) (ℓ:=r.branchAt S)
      (σ:=p.σ.comp φ) (I:=c.fuel.ink) (z:=z) hj ht fit n
  exact (mean_budget ((trial).amp_nonneg hf.k_gt n) hA' (surcharge_nonneg b) he0
    (integral_nonneg fun _ => sq_nonneg _) lower).trans (add_le_add le_rfl budget)
#print axioms haar_slot
end AbsoluteHodge.Bridge.K1
