module
public import Bridge.ScreenPPOutput
public import OAI.NumberTheory.Transcendence.PeriodBounds.FlagInterpolation.DiskAssignment
public import OAI.NumberTheory.Transcendence.PeriodBounds.FlagInterpolation.VariableExponents

/-! Turn the disk interpolation law into a specializing disk for a pair of flags.
Only the active slot moves. The moving exponent controls both the boundary
radius and the inclusion of the smaller disk in the specialized domain. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.PP
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.PeriodBounds
open OAI.NumberTheory.Transcendence.Schanuel.MovingFlags OAI.NumberTheory.Transcendence.Schanuel.CAT
open HodgeBounds SchwarzBounds DigitWindows LimitStates Filter _root_.Topology MarkedSystems
open OAI.NumberTheory.Transcendence.Schanuel.Circuit Arena FlagInterpolation

variable [Digit] [FullBand.Core] {S : Scale ℕ} {k : LogScale S.U} {N : ℕ}
    {V : Chapel} {Z : Type} {a : ℕ → Hour V Z} {lo hi α C : ℝ}
    {n : Type} [Fintype n] [DecidableEq n]

def slice (x : Score S n) (F : ℕ → ℂ → Tape ℂ n) (s : ℕ → ℂ) : Score S n :=
  { x with F := fuse S.U fun i => F i (s i) }

def Centered (t : Tint S k N) (x : Score S n) (F : ℕ → ℂ → Tape ℂ n) : Prop :=
  ∃ d > (0:ℝ), ∀ s : ℕ → ℂ, (∀ᶠ i in S.U, ‖s i‖ ≤ Real.exp (-d * k.height i)) →
    t.L.state (slice x F s).pack = t.L.state x.pack

lemma centered_const (t : Tint S k N) (x : Score S n) (F : ℕ → Tape ℂ n)
    (e : fuse S.U F = x.F) : Centered t x (fun i _ => F i) := by
  refine ⟨1,one_pos,fun _ _ => ?_⟩
  simp only [slice,Score.pack,e]

namespace Device
variable {O : Type*} (D : O → ∀ z, Device a k N hi z) (x : Output a S n)
    (r : ℕ → Region) [S.Brief r]

def Fills (w : World D lo) (F : ℕ → ℂ → Tape ℂ n) : Prop :=
  FillsOn Therm.front.l Therm.front.u
    (fun i => Real.exp (-4 * (k.height i ^ w.e i)/5))
    (fun s => w.tint.L.obj r (slice (w.output x) F s).pack)

lemma fills_of_slides {w : World D lo} {F : ℕ → ℂ → Tape ℂ n}
    (h : w.tint.L.Slides k N)
    {M : ℕ} (hw : InScale M (w.output x).wt) (wide : Wide w.tint.B N M r)
    (scene : Scene S.U N F) (hg : Fits N (w.output x).G) : Fills D x r w F := by
  have hp := Pitch.of_varying k w.limit w.inside.1
  have disks := h hw wide (by infer_instance) scene hg w.inside (show (0:ℝ) < 4/5 by norm_num) hp
  unfold Fills
  have e : (fun i => Real.exp (-4 * (k.height i ^ w.e i)/5)) =
      (fun i => Real.exp (-(4/5) * (k.height i ^ w.e i))) := by
    funext i
    congr 1
    ring
  rw [e]
  exact disks

theorem post_of_fills (tr : S.Trace k)
    (F : World D lo → ℕ → ℂ → Tape ℂ n)
    (fill : ∀ w, Fills D x r w (F w))
    (center : ∀ w, Centered w.tint (w.output x) (F w))
    (pre : (staging D lo C).Pre (fun p =>
      p.1.tint.reading (slice (p.1.output x) (F p.1) p.2.s) r)) :
    (staging D lo C).Post (fun w => w.tint.reading (w.output x) r) := by
  refine .base ⟨_,pre,?_⟩
  intro w
  let b := w.output x
  obtain ⟨d,hd,core⟩ := center w
  let c := max 1 d
  have hc : 0 < c := by unfold c; positivity
  let G (i) := relay (r i) (b.g i)
  obtain ⟨Y,hy,showing⟩ := fill w
  refine ⟨c,hc,fun i z => run (G i).toEquiv (Y i z),?_,?_,?_,?_⟩
  · intro i
    exact (hy i).1.map (PreservesInterpolation.wMap_run _)
  · intro i z hz
    exact ((hy i).2 z hz).run (G i)
  · intro τ
    apply Raw.Shows.run _ G
    apply showing
    filter_upwards [τ.circle] with i hi
    rw [hi,Real.exp_le_exp]
    change -(k.height i ^ w.e i) ≤ -4 * (k.height i ^ w.e i)/5
    linarith [Real.rpow_nonneg (tr.pos i).le (w.e i)]
  intro s hs
  have cen := core s (hs.mono fun i hi => hi.trans (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_right (neg_le_neg (le_max_right ..)) (tr.pos i).le)))
  have gap := (Pitch.of_varying k w.limit w.inside.1).gap (Pitch.self k) w.inside.2 1
  have inside : ∀ᶠ i in S.U, ‖s i‖ ≤ Real.exp (-4 * (k.height i ^ w.e i)/5) := by
    filter_upwards [hs,gap] with i hi hg
    refine hi.trans (Real.exp_le_exp.mpr ?_)
    change 1 * (k.height i ^ w.e i) ≤ k.height i at hg
    linarith [mul_le_mul_of_nonneg_right (show 1 ≤ c from le_max_left ..) (tr.pos i).le,tr.pos i]
  have show' := showing s inside
  change Raw.Shows _ ((w.tint.L.state (slice (w.output x) (F w) s).pack).onBand r) at show'
  rw [cen] at show'
  exact Raw.Shows.run show' G

end Device
end AbsoluteHodge.Bridge.PP
