module
public import Bridge.ScreenPPDisplay

/-! A single common exponent for all packets. Obtain the actual answer
from simultaneous assignments and the lower bound for the chosen grids. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.PP
open OAI.NumberTheory.Transcendence.PeriodBounds
open OAI.NumberTheory.Transcendence.Schanuel.MovingFlags
open HodgeBounds SchwarzBounds DigitWindows LimitStates Filter _root_.Topology
open FlagInterpolation

variable [Digit] [FullBand.Core] {V : Chapel} {Z : Type}
    {a : ℕ → Hour V Z} {S : Scale ℕ} {k : LogScale S.U} {N : ℕ} {lo hi α C : ℝ}

structure Device (a : ℕ → Hour V Z) (k : LogScale S.U) (N : ℕ) (hi : ℝ) (z : Z) where
  arch : ℕ → Arena
  pick (i : ℕ) : (a i).Choice z
  marks (i : ℕ) : Motifs V (arch i)
  W : Square ⟨S,arch⟩ Therm.front
  fervent : Batch.VanishingBatch ⟨S,arch⟩
  c : ℝ
  lamps : Splits → Lamp ⟨S,arch⟩ Therm.front
  assign : SimultaneousAssignments k N W c lamps
  cover (b : ℝ) : 0 < b → b ≤ hi → hi < 1 →
    algebraMap ℝ _ (2 * Therm.front.width * floor hi) ≤ hot k W b

abbrev Scoring (a : ℕ → Hour V Z) (S : Scale ℕ) :=
  ∀ z : Z, (∀ i, (a i).Choice z) → ∀ j, Score S (V.RankI j)

namespace Device
variable {z : Z} (d : Device a k N hi z) (x : Scoring a S)

def view : EvaluationWindow a where
  packet _ := z
  pick := d.pick
  arch := d.arch
  motifs := d.marks

def bad : Set ℝ := reserveDiscontinuities k N d.W

def tint {b : ℝ} (h : b ∈ Set.Ioo 0 1) (safe : b ∉ d.bad) : Tint S k N :=
  let ξ : Splits := ⟨b,b,h.1,le_rfl,h.2⟩
  have g : Generic k N d.W ξ := ⟨safe,safe⟩
  ⟨d.arch,d.W,ξ,d.c,d.lamps ξ,d.assign.lights g,g,d.fervent⟩

def display {b : ℝ} (h : b ∈ Set.Ioo 0 1) (safe : b ∉ d.bad) : Display a k N :=
  ⟨d.tint h safe,fun _ => z,d.pick,d.marks,x z d.pick⟩

variable {O : Type*} (D : O → ∀ z, Device a k N hi z)

def seen (o : O) (v : EvaluationWindow a) : Prop := ∃ z, v = (D o z).view

structure World (D : O → ∀ z, Device a k N hi z) (lo : ℝ) : Type 2 where
  z : Z
  dev : Device a k N hi z
  chosen : ∃ o, dev = D o z
  b : ℝ
  inside : b ∈ Set.Ioo 0 1
  window : b ∈ Set.Ioo lo hi
  safe : b ∉ dev.bad
  e : ℕ → ℝ
  bounds : ∀ i, e i ∈ Set.Icc lo hi
  limit : Tendsto e S.U (𝓝 b)

def showAt (w : World D lo) := w.dev.display x w.inside w.safe

lemma simultaneous [Finite Z] (window : Window α lo hi)
    (complete : Display.Complete (showAt (lo := lo) x D) World.e C) :
    RealizedActive (Display.reading _ _ _ complete)
      (fun o w => seen D o (showAt x D w).view) (P := fun i => (a i).leaf) x N lo hi := by
  intro o
  refine ⟨⋃ z, (D o z).bad,Set.countable_iUnion fun z => (D o z).assign.countable,?_⟩
  intro b inb safe e bounds lim
  have hb : b ∈ Set.Ioo (0:ℝ) 1 :=
    ⟨lt_trans (by linarith [(max_lt_iff.mp window.lower).1] : 0 < lo) inb.1, inb.2.trans window.upper⟩
  have ok (z) : b ∉ (D o z).bad := fun h => safe (Set.mem_iUnion.mpr ⟨z,h⟩)
  let w (z : Z) : World D lo := ⟨z,D o z,⟨o,rfl⟩,b,hb,inb,ok z,e,bounds,lim⟩
  refine ⟨⟨fun z => (D o z).pick,fun z => (D o z).tint hb (ok z)⟩,w,fun z =>
    ⟨⟨z,rfl⟩,rfl,rfl,rfl,rfl,?_⟩⟩
  exact (D o z).cover b hb.1 inb.2.le window.upper

lemma compare [Finite Z] (tr : S.Trace k) (window : Window α lo hi)
    (hc : 0 < C) (f : Framed k Therm.front α (seen D))
    (complete : Display.Complete (showAt (lo := lo) x D) World.e C)
    {B : Type} [Finite B] (q : B → Table S V.RankI → ℝ) (hq : ∀ b, Measurement (q b)) :
    ∃ A : Answer S k N (fun i => (a i).leaf),
      WeakTestAgreement False floor lo hi q A (fun z => x z (A.pick z)) :=
  compare_active tr window hc
    (matched_of_framed f (fun w : World D lo => (showAt x D w).view) World.e C)
    (simultaneous x D window complete) q hq

end Device
end AbsoluteHodge.Bridge.PP
