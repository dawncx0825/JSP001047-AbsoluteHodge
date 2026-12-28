module
public import Bridge.ScreenPPHour
public import Bridge.ScreenPPGrid
public import Bridge.ScreenPPJoint

/-! Assemble the full comparison with a positive active length from the
marked geometric blocks, arithmetic comparison and the diagonal displays. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.PP
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.PeriodBounds
open OAI.NumberTheory.Transcendence.Schanuel.MovingFlags
open HodgeBounds SchwarzBounds DigitWindows LimitStates Filter _root_.Topology MarkedSystems

variable [Digit] [FullBand.Core] {H : Hall} {J : Type} [Fintype J] [DecidableEq J]
    (D : J → UnmarkedBlock H.A H.Mark) (fr : ∀ j, (D j).Frames)
    (X : ∀ j, Screen H (D j).I) {N : ℕ}

abbrev packetHours {Z : Type} (b : ℕ → MarkedOrbitBranch H Z) :=
  fun i => hour D fr (b i)

def scores {Z : Type} (b : ℕ → MarkedOrbitBranch H Z) (S : Scale ℕ) :
    Scoring (packetHours D fr b) S := fun _ p j => (X j).score S b p

universe v

theorem full_of_devices {u : Ultrafilter ℕ} (hu : (u : Filter ℕ) ≤ atTop)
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
        Display.Complete (Device.showAt (lo := lo) (scores D fr X b S) F) Device.World.e C) :
    FullAt (n := fun j => (D j).I) u False floor X N := by
  intro Z _ _ α lo hi w τ _ v hv
  refine ⟨U,hn,0,?_⟩
  intro S k b sch
  have env := environment D fr ii hv w hu sch hn shown
    (Eventually.of_forall fun i => notes (b i) (sch.here i)) E hnN plays
  obtain ⟨O,F,C,hc,test,codes⟩ := supply w b sch.scale env
  intro B _ q hq
  exact Device.compare (scores D fr X b S) F sch.scale.tr w hc (framed_of_edged test) codes q hq

end AbsoluteHodge.Bridge.PP
