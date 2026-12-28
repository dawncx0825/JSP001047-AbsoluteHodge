module
public import Bridge.ScreenPPGrade
public import Bridge.ScreenPPOrbit
public import Bridge.GridCompute
public import Bridge.DiskOrbit

/-! Lift chart motion to the post-computation for an arbitrary band. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.PP.ChartGrid
open OAI.NumberTheory.Transcendence PeriodBounds Schanuel.MovingFlags
open SurfaceEnergy HodgeBounds SchwarzBounds DigitWindows LimitStates Filter FlagInterpolation Device
attribute [local instance] Arena.Facts.holds FullBand.Core.holds FullBand.Nesting.holds

variable [Digit] {V : Chapel} {Z : Type} {d : ℕ → Hour V Z}
    {u : Ultrafilter ℕ} {S : Scale ℕ} {k : LogScale S.U} {N : ℕ} {hi lo C : ℝ}
    {n : Type} [Fintype n] [DecidableEq n]
    (E : ArchCharts V) (G : K1.Choices d u → ∀ z, ChartGrid d k N z)

set_option maxHeartbeats 550000 in
theorem compute_of_boundaries [DiskErrorBound.{0,1}] [StateCosts] [Vec.Meter] [Vec.Density] (tr : S.Trace k) (x : Output d S n)
    (moves : ∀ m z, Vec.Matches (G m z).gauge)
    {M : ℕ} {B : ℝ}
    (A : World (devices E G hi) lo → ℕ → ℂ → Tape ℂ n)
    (scene : ∀ w, Scene S.U N (A w))
    (eq : ∀ w, fuse S.U (fun i => A w i 0) = (w.output x).F)
    (hg : ∀ w : World (devices E G hi) lo, Fits N (w.output x).G)
    (weight : ∀ w : World (devices E G hi) lo, InScale M (w.output x).wt)
    (pre : ∀ R : ℕ → Region, ∀ [S.Brief R] {v : ℝ}, B ≤ v → S.Box R (-v) v →
      (staging (devices E G hi) lo C).Pre (fun p =>
        p.1.tint.reading (slice (p.1.output x) (A p.1) p.2.s) R)) :
    Computable (devices E G hi) x lo C := by
  refine compute E G tr x ?_ A scene eq hg weight pre
  intro m z
  have bad := ((G m z).device E hi).assign.countable
  obtain ⟨b,h,safe⟩ := Set.not_subset.mp
    (show ¬ Set.Ioo (0:ℝ) 1 ⊆ ((G m z).device E hi).bad from by
      intro e
      have h := (bad.mono e).measure_zero MeasureTheory.volume
      simp [Real.volume_Ioo] at h)
  let ξ : Splits := ⟨b,b,h.1,le_rfl,h.2⟩
  have gen : Generic k N (G m z).W ξ := ⟨safe,safe⟩
  refine ⟨moves m z,?_⟩
  exact disk_motion (S := (G m z).station) (G m z).pitched (moves m z) gen

end AbsoluteHodge.Bridge.PP.ChartGrid
