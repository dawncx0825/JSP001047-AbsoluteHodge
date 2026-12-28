module
public import Bridge.K1Audible
public import Bridge.K1MeanRates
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

def MeshPrinciple : Prop :=
  ∀ {k : ℝ} (c : GateScale k) {X : Safe c.fuel.C.mood} {C : Console c.fuel X}
    {b : PairedAnnuli} (u : C.Valid b), C.Exact → C.Aimed b → C.Stable b →
    (∀ l, Continuous (fun w => u.phase (fun _ => w) l)) → PhaseLimit u → MeshTests u

set_option maxHeartbeats 4500000 in
theorem mesh_slot (mesh : MeshPrinciple) (hp : a.TunedIn p t.g) (ha : a.Acts p t.g)
    (hj : 0 ≤ J) (ht : 0 ≤ T) (hd : Depth t S) (hf : ModeEstimates.Fit k η S D)
    (fit : plan.Fits k) (hs : Real.exp (-S true) < t.rs)
    (small : Real.exp (-S false) / t.c ≤ 1/2) (v : t.Eye) {h : ℝ}
    (budget : meanCost (panelAmp V.RankI N J T) (surcharge t.c t.c' (S false))
      (billError t D M J T k η z.1) ≤ h)
    (rev : ∀ n, Jet.Reverb D 1 δ (signal k n) (r.branchAt S) (p.σ.comp φ) c.pod (q.Basic φ k η n)) :
    ∀ᶠ n in atTop, ∀ x : Circle, 2 * ((trial).amp n)^2 ≤
      (∫ w, ((trial).diag n (DiagramBounds.pair x w))^2 ∂circleMeasure) + h := by
  have hz := hd.w.trans (t.c_lt.trans t.c'_rw)
  filter_upwards [cheap_gate r hf hd hs hz hp le_rfl] with n cost x
  have cheap := cost.mono fun _ hi => hi z
  let b := hd.annulusPair v q.e
  have at1 : ModeEstimates.At c.fuel 1 := ModeEstimates.At.one
    (.of_forall fun i => congrFun (c.tick.trans c.step.symm) i)
  have hr : ‖rim (S true) x‖ < t.rs := by
    rw [rim,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]
    simpa using hs
  have h := r.acoustic z hp hd hf at1 v hr n
  obtain ⟨C,u,hA,he,aim,stable,cont,lim,ideal,phase⟩ :=
    audible_console (J:=J) (T:=T) r hp ha hs hj ht h cheap (rev n)
  have test := mesh_calls u cont lim (mesh c u he aim stable cont lim)
  have calls := shell_calls u stable small cont test
  let : IsFiniteMeasure (ENNReal.ofReal (inflation b) • circleMeasure) := by constructor; simp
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
  have lower : Real.sqrt 2 * (trial).amp n ≤
      Real.sqrt (∫ w, (d w)^2 ∂(ENNReal.ofReal (inflation b) • circleMeasure))
        + billError t D M J T k η z.1 := by
    unfold billError
    rw [← add_assoc, Study.amp,show c.fuel.k = k from rfl,← mul_div_assoc,div_le_iff₀ hu,add_mul,add_mul]
    exact ideal.trans (add_le_add (rms.trans (add_le_add le_rfl h.soft.loss)) le_rfl)
  rw [integral_smul_measure,ENNReal.toReal_ofReal (inflation_pos b).le,smul_eq_mul,
    inflation_eq] at lower
  have he0 : 0 ≤ billError t D M J T k η z.1 :=
    add_nonneg (mul_nonneg (Nat.cast_nonneg _) hf.pos.le)
      (mul_nonneg (add_nonneg hj ht) (idealFrac_nonneg ..))
  have hA' : (trial).amp n ≤ panelAmp V.RankI N J T :=
    amp_bound (c:=c) (g:=evaluate q φ k η) (song:=song) (ℓ:=r.branchAt S)
      (σ:=p.σ.comp φ) (I:=c.fuel.ink) (z:=z) hj ht fit n
  exact (mean_budget ((trial).amp_nonneg hf.k_gt n) hA' (surcharge_nonneg b) he0
    (integral_nonneg fun _ => sq_nonneg _) lower).trans (add_le_add le_rfl budget)
#print axioms mesh_slot
end AbsoluteHodge.Bridge.K1
