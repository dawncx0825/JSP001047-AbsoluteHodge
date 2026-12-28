module
public import Bridge.K1BalanceProof
public import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.Balance

@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.K1
open OAI.NumberTheory.Transcendence PeriodBounds HodgeBounds ShearCalibration
open Schanuel Schanuel.Circuit Filter Equiv Arena AnnularComparison
open scoped Alphabet
set_option maxHeartbeats 1400000
variable [Digit] [OriginalSpaceLaws] {F : ThermalInput} [F.Policy] [Fact (FlagTests.FlagTemplateLaws F.C)]
    {X Y : Type} [PeriodBounds.Alphabet X] [PeriodBounds.Alphabet Y] [AddCommGroup X] [AddCommGroup Y]
    {T : Therm} {L : ℕ} {D R ε δ η J : ℝ}
    {r : F.SynchronizedShift F.A} {g : AverageRule F η X Y}

/-- Two closed paths for the given gate and a bound on their initial state.
The difference of the two leg lengths is deliberately left unrestricted. -/
def PathsAt (T : Therm) (L : ℕ) (D ε δ J : ℝ) (g : AverageRule F η X Y)
    (r : F.SynchronizedShift F.A) (s : r.G X) (y : r.G Y) : Prop :=
  ∃ x : F.A (X × Y), Caps T.l T.u x ∧
  ∃ loops : Bool → LoopOperators F η X Y,
    (∀ rev, Trail (Lane F η T D (δ*η)) L x x (loops rev)) ∧
    ∃ σ : Perm X, (∀ n, ∀ᶠ i in F.b.U, g n i = render σ (fun rev => loops rev n i)) ∧
      dist (run (lead σ) (debut r.G T J x)) (s ⊠ y) ≤ ε/5 * √(Real.log F.k)

theorem paths_peak (bal : Balance F T L D R (ε/5) δ η) (he : 0 < ε) (hk : 1 < F.k)
    (wx : width X ≤ R * Real.log F.k) (wy : width Y ≤ R * Real.log F.k)
    (hj : 0 ≤ J) (hjr : J ≤ R)
    {A B : Type} [PeriodBounds.Alphabet A] [PeriodBounds.Alphabet B] (j : Y ≃ A × B)
    {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (s : r.G X)
    (tr : PathsAt T L D ε δ J g r s (r.G.bilevel j u v)) :
    ∀ᶠ b : r.Listener in r.season.L, ∀ U : RectangleSpace F η X Y b.n ⇝ RectangleSpace F η X Y b.n,
      (∀ᶠ i in F.b.U, U.mat i = (g b.n i).val) →
      dist (hallO F.C _) (run U (hallO F.C _)) ≤ δ * uMac F.k b.n →
      Rect.shift U (b.act s).val (AuxiliaryCompletion.put F.Bin (F.stepRead b.n j u v))
        (AuxiliaryCompletion.o F.C F.Bin _) ≤ ε * uMac F.k b.n := by
  obtain ⟨x,cap,loops,trail,σ,eq,near⟩ := tr
  have rig := bal wx wy J hj hjr x cap loops trail σ g eq r
  have h := r.jointEstimate
  filter_upwards [rig, frozen_move h hk (r.season.rings_act s) (h.step j hu hv)
    (by positivity : 0 < ε/5) near] with b fix move U mat base
  simpa only [show 5 * (ε/5) = ε by ring] using move U (fix U mat base)

#print axioms paths_peak
end AbsoluteHodge.Bridge.K1
