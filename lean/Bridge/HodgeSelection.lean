module
public import Bridge.ScreenPPOutput

/-! Keep a property at just one label through arithmetic matching and
exponent selection. A countable exceptional set may depend on the
chosen arithmetic grids, even after the finite queries are compiled. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.PP.Device
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.PeriodBounds
open OAI.NumberTheory.Transcendence.Schanuel.MovingFlags
open HodgeBounds SchwarzBounds DigitWindows LimitStates Filter _root_.Topology MarkedSystems
open FlagInterpolation
variable [Digit] [FullBand.Core] {S : Scale ℕ} {k : LogScale S.U} {N : ℕ}
    {V : Chapel} {Z : Type} {a : ℕ → Hour V Z} {lo hi α C : ℝ}
    {n : Type} [Fintype n] [DecidableEq n]
    {O : Type*} (D : O → ∀ z, Device a k N hi z) (x : Output a S n)

def AtLabel (lo : ℝ) (z : Z) : Prop :=
  ∀ o, ∃ bad : Set ℝ, bad.Countable ∧
    ∀ b ∈ Set.Ioo lo hi, b ∉ bad → ∀ (inside : b ∈ Set.Ioo (0:ℝ) 1)
      (safe : b ∉ (D o z).bad),
      Standard (((D o z).tint inside safe).L.state (x z (D o z).pick).diag)

set_option maxHeartbeats 1900000 in
theorem select_label [Finite Z] (tr : S.Trace k) (win : Window α lo hi)
    (hc : 0 < C) (f : Framed k Therm.front α (seen D))
    (ok : Computable D x lo C) {z : Z} (prof : AtLabel D x lo z)
    {B : Type} [Finite B] (q : B → Table S (fun _ : Unit => n) → ℝ)
    (hq : ∀ d, Measurement (q d)) :
    ∃ A : Answer S k N (fun i => (a i).leaf),
      Standard ((A.tint z).L.state (x z (A.pick z)).diag) ∧
      ∀ d i, q d ((A.tint i).table (fun _ : Unit => x i (A.pick i))) =
        q d ((A.tint z).table (fun _ : Unit => x z (A.pick z))) := by
  let t := outputReading D x ok
  obtain ⟨e,he,converge⟩ := prefix_exponents win.open_lt
  obtain ⟨s,cs,vs,checks⟩ := t.compile_list tr q hq (valid_window win hc) he
  obtain ⟨bound,o,grow,pairs⟩ :=
    matched_of_framed f (fun w : World D lo => w.dev.view) World.e C s cs vs
  obtain ⟨bad,hb,good⟩ := prof o
  obtain ⟨b,inb,safe⟩ := select win.open_lt (bad ∪ ⋃ i, (D o i).bad)
    (hb.union (Set.countable_iUnion fun i => (D o i).assign.countable))
  obtain ⟨ix,within,lim⟩ := converge S.U bound grow b inb
  have inside : b ∈ Set.Ioo (0:ℝ) 1 :=
    ⟨lt_trans (by linarith [(max_lt_iff.mp win.lower).1] : 0 < lo) inb.1, inb.2.trans win.upper⟩
  have clear (i) : b ∉ (D o i).bad := fun h => safe (.inr (Set.mem_iUnion.mpr ⟨i,h⟩))
  let w (i : Z) : World D lo :=
    ⟨i,D o i,⟨o,rfl⟩,b,inside,inb,clear i,_,fun m => he (ix m),lim⟩
  refine ⟨⟨fun i => (D o i).pick,fun i => (D o i).tint inside (clear i)⟩,
    good b inb (fun h => safe (.inl h)) inside (clear z),?_⟩
  intro d i
  exact checks (w i) (w z) within rfl rfl (pairs _ _ ⟨i,rfl⟩ ⟨z,rfl⟩) d

#print axioms select_label
end AbsoluteHodge.Bridge.PP.Device
