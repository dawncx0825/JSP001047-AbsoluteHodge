module
public import Bridge.ScreenPPAdmit
public import Bridge.ScreenPPDouble
public import Bridge.ScreenPPTransitions
public import Bridge.GridBoundaries

/-! One circle computation suffices for each independent disk. Combine their centers in the common family of worlds before restricting to smaller bands. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.PP.Device
open OAI.NumberTheory.Transcendence PeriodBounds Schanuel.MovingFlags
open HodgeBounds SchwarzBounds DigitWindows LimitStates Filter Matrix FlagInterpolation SurfaceEnergy
open scoped Alphabet

variable [Digit] [FullBand.Core] {S : Scale ℕ} {k : LogScale S.U} {N : ℕ}
    {n : Type} [Fintype n] [DecidableEq n]
    {V : Chapel} {Z : Type} {a : ℕ → Hour V Z} {lo hi C : ℝ}
    {O : Type*} {D : O → ∀ z, Device a k N hi z} {x : Output a S n}

abbrev centers (D : O → ∀ z, Device a k N hi z) (lo : ℝ) (w : World D lo) := w.tint
abbrev rims (D : O → ∀ z, Device a k N hi z) (lo C : ℝ) (p : Rotations D lo C) := p.1.tint

theorem rim_anchors (D : O → ∀ z, Device a k N hi z) (lo C : ℝ) :
    Anchors (rims D lo C) (staging D lo C).Before where
  hot _ _ _ := .base (.hot (Few.tag ..))
  cold _ _ _ := .base (.cold (Few.tag ..))

theorem center_anchors (D : O → ∀ z, Device a k N hi z) (lo C : ℝ) :
    Anchors (centers D lo) (staging D lo C).After where
  hot _ _ _ := .base (Lineup.after_of_constant (.base (.hot (Few.tag ..))))
  cold _ _ _ := .base (Lineup.after_of_constant (.base (.cold (Few.tag ..))))

theorem before_iff (y : Rotations D lo C → Score S n) :
    Reads (rims D lo C) (staging D lo C).Before y ↔ Border y := Iff.rfl

abbrev AtCenter (D : O → ∀ z, Device a k N hi z) (lo C : ℝ) (x : Output a S n) :=
  Reads (centers D lo) (staging D lo C).After (fun w => w.output x)

theorem Computable.at_center (h : Computable D x lo C) : AtCenter D lo C x :=
  ⟨0,fun R _ _ _ box => h R box⟩

attribute [local instance] FullBand.Nesting.holds

theorem AtCenter.compute (h : AtCenter D lo C x)
    (tr : S.Trace k) : Computable D x lo C := by
  obtain ⟨B,ok⟩ := h
  exact computable_of_wide D x tr (B := B) ok

variable {u : Ultrafilter ℕ} {E : ArchCharts V}
    {G : K1.Choices a u → ∀ z, ChartGrid a k N z}

theorem Admits.specialize [DiskErrorBound.{0,1}] [StateCosts] [Vec.Meter] [Vec.Density]
    (tr : S.Trace k) (moves : ∀ m z, Vec.Matches (G m z).gauge)
    (h : Admits (ChartGrid.devices E G hi) lo C x)
    {M : ℕ} (hg : ∀ w : World (ChartGrid.devices E G hi) lo, Fits N (w.output x).G)
    (weight : ∀ w : World (ChartGrid.devices E G hi) lo, InScale M (w.output x).wt) :
    AtCenter (ChartGrid.devices E G hi) lo C x := by
  obtain ⟨A,sc,eq,B,pre⟩ := h
  exact (ChartGrid.compute_of_boundaries E G tr x moves (B := B)
    A sc eq hg weight pre).at_center

end AbsoluteHodge.Bridge.PP.Device
