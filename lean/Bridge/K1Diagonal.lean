module
public import Bridge.K1Played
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

theorem slot_phase (hp : a.TunedIn p t.g) {hd : Depth t S} (hs : Real.exp (-S true) < t.rs)
    {v : t.Eye} {x : Circle} {P A : ℝ}
    (h : (q.loopData z).Acoustic p c.fuel k η n (rim (S true) x) hd v P A)
    (cheap : ∀ᶠ i in atTop, (r.branchAt S).Sturdy (p.σ.comp φ) (VolumeComparison.tick i) δ
       (evaluate q φ k η n z i)) (w : Circle) :
    (trial).diag n (DiagramBounds.pair x w) =
      Rect.shift (h.polished.phase (fun _ => w)) (hallO c.fuel.C _)
        (c.fuel.stepRead n (windings plan z).rack.partition J (J+T)) (hallO c.fuel.C _) /
        uMac c.fuel.k n := by
  let sc := trial
  let θ := DiagramBounds.pair x w
  have fr := pilot_frugal (c := c) (θ := θ) cheap
  let g := (sc.action n θ).toAdmissibleGate fr.1
  have eq : ∀ᶠ i in c.fuel.C.U, g.mat i = (h.polished.phase (fun _ => w)).mat i := by
    filter_upwards [pilot_matrix (c := c) cheap θ] with i hi
    exact hi.trans (annular_eval (z:=z) (c:=c) r hp hd hs v x w i)
  have act := AdmissibleGate.run_congr (C := c.fuel.C) eq
    (TorchScene.edge c.fuel n (sc.mode n) sc.partition J (J+T))
  unfold g at act
  rw [Mov.run_toHatch] at act <;> try exact fr.1
  exact congrArg (fun y => dist (TorchScene.edge c.fuel n (sc.mode n) sc.partition J (J+T)) y / uMac c.fuel.k n) act

#print axioms slot_phase
end AbsoluteHodge.Bridge.K1
