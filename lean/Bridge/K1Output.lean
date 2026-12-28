module
public import Bridge.K1Display
public import Bridge.K1Jobs

/-! The positive-length comparison can be assembled from the
single-embedding geometric preparation and displayed grids. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.K1
open OAI.NumberTheory.Transcendence PeriodBounds HodgeBounds FourierGates Filter
open Schanuel ShiftedLattice MovingFlags VolumeComparison PriceSelection
open PP SchwarzBounds LimitStates MarkedSystems Topology

variable [Digit] [FullBand.Core] [StateSpace.CoreLaw]
    [FieldComparison.CentroidCosts] [InterpolationSystem]
    [JointSelection] [RationalTests.Stock] [ArrayRecovery]
    {V : Chapel} {I : Type} [Finite I] {a : ℕ → Hour V I}
    {S : Scale ℕ} {k : LogScale S.U} {N : ℕ} {α hi : ℝ}

lemma visible {U : Ultrafilter ℕ} (free : U.toFilter ≤ atTop) (tr : S.Trace k)
    (E : ArchCharts V) {F : Choices a U → ∀ z, Device a k N hi z}
    (displays : ∀ m z, Deposited E (F m z))
    (jobs : Preparation k Therm.front (Device.seen F) α) :
    Edged k Therm.front α (Device.seen F) := by
  refine edged (tickets a free) k Therm.front (Device.seen F) tr.large ?_ ?_
    (of_probes _ _ _ _ (probes_of_jobs _ _ _ free jobs))
  · exact sub_nonneg.mpr Therm.front_lt.le
  · rintro m v ⟨z,rfl⟩ d r
    exact (profiled tr (displays m z)).quiet tr.large d r

theorem full_of_jobs {u : Ultrafilter ℕ} (hu : (u : Filter ℕ) ≤ atTop)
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
        Preparation k Therm.front (Device.seen F) α ∧
        Device.Computable F (fun _ p => X.score S b p) lo C) :
    FullAt u False PP.floor (fun _ : Unit => X) N := by
  refine full_of_output hu D fr X ii hn shown E hnN plays notes ?_
  intro Z _ _ α lo hi win S k b scale env
  obtain ⟨F,C,hc,displays,jobs,compute⟩ := supply win b scale env
  exact ⟨_,F,C,hc,visible hu scale.tr E displays jobs,compute⟩

end AbsoluteHodge.Bridge.K1
