module
public import Bridge.ScreenPPMark
public import Bridge.ScreenPPFull

/-! Allow the target panel to have a different rank from every geometric block.
A finite expression computed after specialization suffices for each band.
A directly marked geometric block is one instance. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.PP
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.PeriodBounds
open OAI.NumberTheory.Transcendence.Schanuel.MovingFlags
open HodgeBounds SchwarzBounds DigitWindows LimitStates Filter _root_.Topology MarkedSystems

variable [Digit] [FullBand.Core] {S : Scale ℕ} {k : LogScale S.U} {N : ℕ}
    {V : Chapel} {Z : Type} {a : ℕ → Hour V Z} {lo hi α C : ℝ}
    {n : Type} [Fintype n] [DecidableEq n]

abbrev Output (a : ℕ → Hour V Z) (S : Scale ℕ) (n : Type) [Fintype n] [DecidableEq n] :=
  ∀ z : Z, (∀ i, (a i).Choice z) → Score S n

namespace Device
variable {O : Type*} (D : O → ∀ z, Device a k N hi z) (x : Output a S n)

abbrev staging (lo C : ℝ) :=
  lineup (fun w : World D lo => w.dev.view) World.e k C

def World.output {D : O → ∀ z, Device a k N hi z} (w : World D lo) :=
  x w.z w.dev.pick

def World.tint {D : O → ∀ z, Device a k N hi z} (w : World D lo) :=
  w.dev.tint w.inside w.safe

def Computable (lo C : ℝ) : Prop :=
  ∀ r : ℕ → Region, ∀ [S.Brief r] {l h : ℝ}, S.Box r l h →
    (staging D lo C).Post (fun w => w.tint.reading (w.output x) r)

@[implicit_reducible] def outputReading (ok : Computable D x lo C) :
    Reading (staging D lo C) (fun _ : Unit => n) where
  read _ r _ w := w.tint.reading (w.output x) r
  post _ r _ _ _ box := ok r box

lemma output_realized [Finite Z] (window : Window α lo hi) (ok : Computable D x lo C) :
    RealizedActive (outputReading D x ok)
      (fun o w => seen D o w.dev.view) (P := fun i => (a i).leaf)
      (fun z p _ => x z p) N lo hi := by
  intro o
  refine ⟨⋃ z, (D o z).bad,Set.countable_iUnion fun z => (D o z).assign.countable,?_⟩
  intro b inb safe e bounds lim
  have hb : b ∈ Set.Ioo (0:ℝ) 1 :=
    ⟨lt_trans (by linarith [(max_lt_iff.mp window.lower).1] : 0 < lo) inb.1, inb.2.trans window.upper⟩
  have clear (z) : b ∉ (D o z).bad := fun h => safe (Set.mem_iUnion.mpr ⟨z,h⟩)
  let w (z : Z) : World D lo := ⟨z,D o z,⟨o,rfl⟩,b,hb,inb,clear z,e,bounds,lim⟩
  refine ⟨⟨fun z => (D o z).pick,fun z => (D o z).tint hb (clear z)⟩,w,fun z =>
    ⟨⟨z,rfl⟩,rfl,rfl,rfl,rfl,?_⟩⟩
  exact (D o z).cover b hb.1 inb.2.le window.upper

lemma compare_output [Finite Z] (tr : S.Trace k) (window : Window α lo hi)
    (hc : 0 < C) (f : Framed k Therm.front α (seen D))
    (ok : Computable D x lo C)
    {B : Type} [Finite B] (q : B → Table S (fun _ : Unit => n) → ℝ)
    (hq : ∀ b, Measurement (q b)) :
    ∃ A : Answer S k N (fun i => (a i).leaf),
      WeakTestAgreement False floor lo hi q A (fun z _ => x z (A.pick z)) :=
  compare_active tr window hc
    (matched_of_framed f (fun w : World D lo => w.dev.view) World.e C)
    (output_realized D x window ok) q hq

lemma computable_of_marks (x' : Scoring a S) (j : V.J)
    (tr : S.Trace k) (window : Window α lo hi) (hc : 0 < C)
    (hs : HeightSpread S.U a)
    (hm : Display.Physical (showAt (lo := lo) x' D) World.e C) :
    Computable D (fun z p => x' z p j) lo C := by
  have hl : 0 < lo := by linarith [(max_lt_iff.mp window.lower).1]
  intro r _ l h box
  obtain ⟨b,hb⟩ := hm j r box
  exact Display.from_chosen j r (showAt (lo := lo) x' D) World.e C tr hc hl
    (fun w i => (w.bounds i).1) hs hb

end Device

universe v

theorem full_of_output {u : Ultrafilter ℕ} (hu : (u : Filter ℕ) ≤ atTop)
    {H : Hall} {J : Type} [Fintype J] [DecidableEq J]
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
      ∃ (O : Type v) (F : O → ∀ z, Device (packetHours D fr b) k N hi z) (C : ℝ),
        0 < C ∧ Edged k Therm.front α (Device.seen F) ∧
        Device.Computable F (fun _ p => X.score S b p) lo C) :
    FullAt u False floor (fun _ : Unit => X) N := by
  intro Z _ _ α lo hi w τ _ v hv
  refine ⟨U,hn,0,?_⟩
  intro S k b sch
  have env := environment D fr ii hv w hu sch hn shown
    (Eventually.of_forall fun i => notes (b i) (sch.here i)) E hnN plays
  obtain ⟨O,F,C,hc,test,codes⟩ := supply w b sch.scale env
  intro B _ q hq
  exact Device.compare_output F (fun _ p => X.score S b p) sch.scale.tr w hc (framed_of_edged test) codes q hq

end AbsoluteHodge.Bridge.PP
