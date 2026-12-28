module
public import Bridge.ScreenPPGrade
public import Bridge.ScreenPPOrbit
public import Bridge.GridEdged

/-! Lift chart motion to the post-computation for an arbitrary band. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.PP.ChartGrid
open OAI.NumberTheory.Transcendence PeriodBounds Schanuel.MovingFlags
open HodgeBounds SchwarzBounds DigitWindows LimitStates Filter FlagInterpolation Device
attribute [local instance] Arena.Facts.holds FullBand.Core.holds FullBand.Nesting.holds

variable [Digit] {V : Chapel} {Z : Type} {d : ℕ → Hour V Z}
    {u : Ultrafilter ℕ} {S : Scale ℕ} {k : LogScale S.U} {N : ℕ} {hi lo C : ℝ}
    {n : Type} [Fintype n] [DecidableEq n]
    (E : ArchCharts V) (G : K1.Choices d u → ∀ z, ChartGrid d k N z)

set_option maxHeartbeats 550000 in
theorem compute (tr : S.Trace k) (x : Output d S n)
    (moves : ∀ m z, Vec.Matches (G m z).gauge ∧ OrbitDisks (G m z).station)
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
  refine computable_of_circles _ _ tr A scene eq hg weight ?_ pre
  rintro ⟨z,dev,⟨m,rfl⟩,b,h,_,safe,_⟩
  exact (G m z).slides E (moves m z).1 (moves m z).2 h safe

end AbsoluteHodge.Bridge.PP.ChartGrid
