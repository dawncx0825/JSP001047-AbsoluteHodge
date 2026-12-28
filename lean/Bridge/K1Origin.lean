module
public import Bridge.K1Cheap
public import Bridge.K1PacketRadial
import OAI.NumberTheory.Transcendence.VolumeComparison.GateCompiler.PacketBounds

/-! Turn the evaluated pure phase into an admissible gate. The rate over
the charge filter gives the displacement of the actual zero vertex. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.K1
open OAI.NumberTheory.Transcendence PeriodBounds HodgeBounds FourierGates Filter
open Schanuel.Circuit Schanuel.Presentation Schanuel.ShiftedLattice VolumeComparison
open HodgeBounds.DiagramBounds Seating Arena
open OAI.Analysis.Harmonic
open scoped Alphabet

variable {K : Type} [Field K] {ℓ : PrescribedBranch K} {σ : K →+* ℂ}
    {k δ J T : ℝ} {c : GateScale k} {θ : Spin}

def Frugal {ι : Type} [OperatorBounds] (C : PriceSystem ι) {X : Safe C.mood} (a : Mov X X) (L : ℝ) : Prop :=
  a.Flat ∧ dist (hallO C X) (a.act C (hallO C X)) ≤ L

theorem pilot_frugal [OperatorBounds] {X : Reg ℕ} {g : Fleet Bool K X}
    (cheap : ∀ᶠ i in atTop, ℓ.Sturdy σ (VolumeComparison.tick i) δ (g i)) :
    Frugal c.pod.C (ℓ.play c.pod.b σ (fun _ => θ) X g) δ := by
  let p := fun _ : ℕ => ℓ.port σ θ
  have h : ∀ᶠ i in c.pod.b.U, ℓ.Sturdy σ (c.pod.b.t i) δ (g i) := by
    rw [c.tick]
    exact cheap.filter_mono c.free
  have hr : ∀ᶠ i in c.pod.b.U, (p i).Rated (c.pod.b.t i) δ (g i) :=
    h.mono fun _ k => (k _).1
  refine ⟨Mov.flat_of_det _ ?_,(earnings_pilot c.pod.C p hr).dist_le⟩
  filter_upwards [h] with i hi
  have tr := pilot_spec (m := c.pod.b.arch) (p := p) (A := g) hr (hi θ).1.qualified
  change ‖((pilot c.pod.b.arch p X g).mat i).det‖ = 1
  rw [←hereGL_val,tr.2.1]
  exact (hi θ).2

variable [Digit] [OriginalSpaceLaws] {F : ThermalInput}
    [F.Policy] [Fact (FlagTests.FlagTemplateLaws F.C)]
    {r : F.SynchronizedShift F.A} {s : Study r} {n : ℕ}

def NearZero {F : ThermalInput} [F.Policy] [Fact (FlagTests.FlagTemplateLaws F.C)]
    {r : F.SynchronizedShift F.A} (s : Study r) (δ : ℝ) (n : ℕ) (θ : Spin) : Prop :=
  ∃ U : AdmissibleGate (s.lab n) (s.lab n),
    U.mat = (s.action n θ).mat ∧ s.moved n θ = run U (s.edge n) ∧
    dist (s.o n) (run U (s.o n)) ≤ δ * uMac F.k n

theorem near_of_frugal (h : Frugal (ι := F.ι) F.C (s.action n θ) (δ * uMac F.k n)) :
    NearZero s δ n θ := by
  let U := (s.action n θ).toAdmissibleGate h.1
  refine ⟨U,rfl,?_,?_⟩
  · rw [Study.edge,← AuxiliaryCompletion.put_run]
    unfold U
    rw [Mov.run_toHatch]
    rfl
  · rw [Study.o,← AuxiliaryCompletion.put_run,AuxiliaryCompletion.dist_put]
    unfold U
    rw [Mov.run_toHatch,TorchScene.o,←Hall.hallO_pair,←Hall.hallO_pair]
    exact h.2

variable {B : Type} [Fintype B] {ι : B → Type} [∀ z, Finite (ι z)]
    {N : ℕ} {R : B → ℕ → Type} {p : Plan R N}
    [c.fuel.Policy] [Fact (FlagTests.FlagTemplateLaws c.fuel.C)] {M : ℕ → Reg ℕ}
    {g : ∀ n, (counter k M n).GateEvaluation (p.inputsOf ι) (Fleet Bool K)}
    {I : c.fuel.SynchronizedShift c.fuel.A} {song : Spin → BlockStates ι R c.fuel.A}
    {z : B × Fin N}

lemma near_slot
    (h : ∀ᶠ i in atTop, ℓ.Sturdy σ (VolumeComparison.tick i) (δ * uMac k n) (g n z i)) :
    NearZero (slotStudy ℓ σ g I song J T z) δ n θ := by
  apply near_of_frugal
  exact pilot_frugal (c := c) (θ := θ) h

end AbsoluteHodge.Bridge.K1
