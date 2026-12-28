module
public import Bridge.ScreenPPStill
public import Bridge.ScreenPPBorder
public import Bridge.GridSample
public import Bridge.OrbitRealSource
public import Bridge.ScreenVariable

/-! Use the same boundary condition for ordinary and for moving active flags. This isolates the arithmetic preparation from the pre-specialization calculation. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge
open OAI.NumberTheory.Transcendence PeriodBounds Schanuel.MovingFlags
open HodgeBounds SchwarzBounds DigitWindows LimitStates Filter Matrix FlagInterpolation MarkedSystems
open scoped Alphabet Topology

namespace PP.Device
variable [Digit] [FullBand.Core] {S : Scale ℕ} {k : LogScale S.U} {N : ℕ}
    {n : Type} [Fintype n] [DecidableEq n]
    {V : Chapel} {Z : Type} {a : ℕ → Hour V Z} {lo hi C : ℝ}
    {O : Type*} {D : O → ∀ z, Device a k N hi z}

def Admits (D : O → ∀ z, Device a k N hi z) (lo C : ℝ) (x : Output a S n) : Prop :=
  ∃ A : World D lo → ℕ → ℂ → Tape ℂ n,
    (∀ w, Scene S.U N (A w)) ∧
    (∀ w, fuse S.U (fun i => A w i 0) = (w.output x).F) ∧
    Border (fun p : Rotations D lo C => slice (p.1.output x) (A p.1) p.2.s)

theorem Border.seed (j : V.J) (x : Output a S (V.RankI j))
    (A : World D lo → ℕ → ℂ → Tape ℂ (V.RankI j))
    (tr : S.Trace k) (hc : 0 < C) (hl : 0 < lo) (h : HeightSpread S.U a)
    {B : ℝ} (hs : ∀ R : ℕ → Region, ∀ [S.Brief R] {v : ℝ}, B ≤ v → S.Box R (-v) v →
       ∃ b, BoundaryCode D j x A R b C) :
    Border (fun p : Rotations D lo C => slice (p.1.output x) (A p.1) p.2.s) := by
  refine ⟨B,?_⟩
  intro R _ v hv box
  obtain ⟨b,hb⟩ := hs R hv box
  exact sample_pre D j x A R tr hc hl h hb

theorem Admits.still {x : Output a S n} (F : World D lo → ℕ → Tape ℂ n)
    (sc : ∀ w, Scene S.U N (fun i _ => F w i))
    (eq : ∀ w, fuse S.U (F w) = (w.output x).F)
    (edge : Border (fun p : Rotations D lo C => p.1.output x)) :
    Admits D lo C x := by
  refine ⟨fun w i _ => F w i,sc,eq,?_⟩
  simpa only [slice,eq] using edge

end PP.Device

namespace Disk.LineSource
open PP Device OrbitFrame
variable [Digit] [FullBand.Core] {W : Hall} {J n : Type} [Fintype J] [DecidableEq J]
  [Fintype n] [DecidableEq n] {L : J → LineSource W} {X : Screen W n}
  {Z : Type} {S : Scale ℕ} {k : LogScale S.U} {b : ℕ → MarkedOrbitBranch W Z}
  {N : ℕ} {lo hi C : ℝ} {O : Type*}
  {D : O → ∀ z, Device (packetHours (blocks L) (family L) b) k N hi z}

theorem admits_still (fit : X.Fits N) (moves : Moves X.F)
    (cl : MarkedOrbitBranch.Clusters S.U b)
    (edge : Border (fun p : Rotations D lo C => X.score S b p.1.dev.pick)) :
    Admits D lo C (fun _ p => X.score S b p) := by
  refine Admits.still (fun w i => X.F ((b i).plays (w.dev.pick i))) ?_ (fun _ => rfl) edge
  intro w
  apply moves.still _ fit.self_of_nhds.1
  intro s hs
  exact (cl s hs).mono fun i h => h (w.dev.pick i)

end Disk.LineSource
end AbsoluteHodge.Bridge
