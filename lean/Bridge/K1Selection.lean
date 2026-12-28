module
public import Bridge.K1Criterion
public import Bridge.K1Output
public import OAI.NumberTheory.Transcendence.PeriodBounds.FieldComparison.InequalityResults
public import OAI.NumberTheory.Transcendence.VolumeComparison.PriceSelection.PriceExistence

/-! Apply the price selection theorems to the gate-level criterion. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.K1
open OAI.NumberTheory.Transcendence PeriodBounds HodgeBounds FourierGates Filter
open Schanuel ShiftedLattice MovingFlags VolumeComparison PriceSelection
open PP SchwarzBounds LimitStates MarkedSystems Topology

attribute [local instance] FieldComparison.CentroidCosts.holds JointSelection.of_prerequisites

variable [Digit] [FullBand.Core] [StateSpace.CoreLaw]
    [OriginalSpaceLaws] [ResidueTerms.Claims]
    [PeriodBounds.FlagTests.Optics] [RationalTests.Stock] [ArrayRecovery]
    {V : Chapel} {I : Type} [Finite I] {a : ℕ → Hour V I}
    {S : Scale ℕ} {k : LogScale S.U} {N : ℕ} {α hi : ℝ}

theorem full_of_circuits {u : Ultrafilter ℕ} (hu : (u : Filter ℕ) ≤ atTop)
    {H : Hall} {J n : Type} [Fintype J] [DecidableEq J] [Fintype n] [DecidableEq n]
    (D : J → UnmarkedBlock H.A H.Mark) (fr : ∀ j, (D j).Frames)
    (X : Screen H n)
    (ii : Complex.I ∈ H.E) {U : Set H.Mark} (hn : U ∈ 𝓝 H.zero)
    (shown : ∀ j, (D j).ShownOn U H.eval (fr j))
    (E : ArchCharts (chapel D)) (hnN : 1 ≤ N) (plays : ∀ j, (E j).Plays N)
    (notes : ∀ {Z : Type} [Finite Z] [Nonempty Z] (b : MarkedOrbitBranch H Z),
      b.In U → ∀ j, ∃ z, (hour D fr b).Sounds j z)
    (supply : ∀ {Z : Type} [Finite Z] [Nonempty Z] {α lo hi : ℝ}, Window α lo hi →
      ∀ {S : Scale ℕ} {k : LogScale S.U} (b : ℕ → MarkedOrbitBranch H Z),
      ArithmeticScale S k → KEnv k (packetHours D fr b) E N α →
      ∃ (F : Choices (packetHours D fr b) u → ∀ z, Device (packetHours D fr b) k N hi z)
        (C : ℝ), 0 < C ∧ (∀ m z, Deposited E (F m z)) ∧
        Circuits k Therm.front (Device.seen F) α ∧
        Device.Computable F (fun _ p => X.score S b p) lo C) :
    FullAt u False PP.floor (fun _ : Unit => X) N := by
  refine full_of_jobs hu D fr X ii hn shown E hnN plays notes ?_
  intro Z _ _ α lo hi win S k b scale env
  obtain ⟨F,C,hc,displays,circuit,compute⟩ := supply win b scale env
  exact ⟨F,C,hc,displays,preparation_of_circuits _ _ _ circuit,compute⟩

end AbsoluteHodge.Bridge.K1
