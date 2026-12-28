module
public import Bridge.K1Diagonal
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

omit [Digit] in
private lemma scale_mean {L u a m e : ℝ} (hu : 0 < u)
    (bound : Real.sqrt 2 * L ≤ a * u + m * u + e * u) :
    Real.sqrt 2 * (L / u) ≤ a + m + e := by
  rw [← mul_div_assoc,div_le_iff₀ hu,add_mul,add_mul]
  exact bound

theorem annular_slot (hp : a.TunedIn p t.g) (ha : a.Acts p t.g)
    (hj : 0 ≤ J) (ht : 0 ≤ T) (hd : Depth t S) (hf : ModeEstimates.Fit k η S D)
    (hs : Real.exp (-S true) < t.rs) (v : t.Eye) (x : Circle)
    (cheap : ∀ᶠ i in atTop, (r.branchAt S).Sturdy (p.σ.comp φ) (VolumeComparison.tick i) δ
       (evaluate q φ k η n z i)) :
    let b := hd.annulusPair v q.e
    ∃ (C : Console c.fuel ((windings plan z).stageAx c.fuel k η n)) (u : C.Valid b),
      C.A = ModeEstimates.rad 1 M k η n ∧ C.Exact ∧ C.Aimed b ∧ C.Stable b ∧
      ∀ μ : Measure Circle, IsFiniteMeasure μ →
        (∀ l, Continuous (fun w => u.phase (fun _ => w) l)) → callBound u μ →
        Real.sqrt 2 * (trial).amp n ≤
          Real.sqrt (∫ w, ((trial).diag n (DiagramBounds.pair x w))^2 ∂μ)
          + ModeEstimates.fee t D M * η + (J+T) *
            idealFrac (Nat.card (AllReal (V.oneBlock z.1).rank)) (t.peak (V.oneBlock z.1)) k := by
  intro b
  have at1 : ModeEstimates.At c.fuel 1 := ModeEstimates.At.one
    (.of_forall fun i => congrFun (c.tick.trans c.step.symm) i)
  have hr : ‖rim (S true) x‖ < t.rs := by
    rw [rim,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]
    simpa using hs
  have h := r.acoustic z hp hd hf at1 v hr n
  obtain ⟨C,u,hA,he,aim,stable,ideal,phase⟩ :=
    solo_console (J:=J) (T:=T) hf.k_gt hj ht ha h
  refine ⟨C,u,hA,he,aim,stable,?_⟩
  intro μ fin cont calls
  have hu := uMac_pos hf.k_gt n
  let d := fun w => (trial).diag n (DiagramBounds.pair x w)
  have same (w) : dist (u.phase (fun _ => w) false) (u.phase (fun _ => w) true) =
      d w * uMac k n := by
    unfold d
    rw [phase,slot_phase (J:=J) (T:=T) r song hp hs h cheap w]
    exact (div_mul_cancel₀ _ hu.ne').symm
  have rms := annular_rms u aim cont calls
  simp_rw [same,mul_pow] at rms
  rw [integral_mul_const, Real.sqrt_mul' _ (sq_nonneg _), Real.sqrt_sq hu.le,hA] at rms
  rw [idealErr_eq] at ideal
  apply scale_mean hu
  exact ideal.trans (add_le_add (rms.trans (add_le_add le_rfl h.soft.loss)) le_rfl)
#print axioms annular_slot
end AbsoluteHodge.Bridge.K1
