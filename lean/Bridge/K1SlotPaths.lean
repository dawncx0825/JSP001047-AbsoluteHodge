module
public import Bridge.K1GridProof
public import Bridge.K1Paths
public import Bridge.K1Cheap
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

open ShearCalibration
variable {L : ℕ} {R E A h : ℝ}

theorem slot_paths (hp : a.TunedIn p t.g) (hd : Depth t S) (hs : Real.exp (-S true) < t.rs)
    (hz : Real.exp (-S false) < t.rw) (v : t.Eye)
    (hf : ModeEstimates.Fit k η S D) (fee : ModeEstimates.fee t D M * η ≤ δ)
    (bal : Balance c.fuel Therm.front L E R (tolerance A h / 5) δ η)
    (he : 0 < tolerance A h) (hk : 1 < k)
    (hj : 0 ≤ J) (hv : 0 ≤ J+T) (hr : J ≤ R)
    (wx : width (plan.M V.RankI z) ≤ R * Real.log k)
    (tr : ∀ θ : Spin,
      letI : AddCommGroup (windings plan z).X := inferInstanceAs (AddCommGroup (plan.M V.RankI z))
      letI : AddCommGroup (windings plan z).Y := inferInstanceAs (AddCommGroup (plan.M V.RankI z))
      PathsAt Therm.front L E (tolerance A h) δ J
        ((q.loopData z).gong c.fuel η p (rim (S true) (θ true))
          (fun _ => (hd.annulusPair v q.e).phase (θ false)))
        c.fuel.ink ((trial).seed θ)
        (c.fuel.ink.G.bilevel (windings plan z).rack.partition J (J+T))) :
    PeakOnly (trial) A h := by
  intro θ
  let : AddCommGroup (windings plan z).X := inferInstanceAs (AddCommGroup (plan.M V.RankI z))
  let : AddCommGroup (windings plan z).Y := inferInstanceAs (AddCommGroup (plan.M V.RankI z))
  have move := paths_peak bal he hk wx wx hj hr (windings plan z).rack.partition hj hv
    ((trial).seed θ) (tr θ)
  have cheap := cheap_gate r hf hd hs hz hp fee
  nth_rw 2 [← c.fuel.ink.season.large] at cheap
  rw [eventually_map] at cheap
  filter_upwards [move,cheap] with b bound cost U mat
  have co := cost.mono fun _ h => h z
  have fr := pilot_frugal (c := c) (θ := θ) co
  apply bound U
  · filter_upwards [pilot_matrix (c := c) co θ] with i hi
    rw [mat]
    have eq : θ = DiagramBounds.pair (θ true) (θ false) := by funext x; cases x <;> rfl
    refine hi.trans ?_
    conv_lhs => rw [eq]
    exact annular_eval (n:=b.n) (z:=z) (c:=c) r hp hd hs v (θ true) (θ false) i
  · let g := ((trial).action b.n θ).toAdmissibleGate fr.1
    have eq : ∀ᶠ i in c.fuel.C.U, U.mat i = g.mat i := .of_forall fun i => congrFun mat i
    rw [AdmissibleGate.run_congr (C := c.fuel.C) eq]
    unfold g
    rw [Mov.run_toHatch]
    · exact fr.2
    · exact fr.1

#print axioms slot_paths
end AbsoluteHodge.Bridge.K1
