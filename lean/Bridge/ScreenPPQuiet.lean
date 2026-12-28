module
public import Bridge.ScreenPPCost
public import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Laws.Core
public import OAI.NumberTheory.Transcendence.PeriodBounds.FullBand.Core

/-! The good profiles of the archimedean chart control the errors on every
band. This reduces matching along an entire prefix to comparison of probes. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.PP
open OAI.NumberTheory.Transcendence.PeriodBounds
open OAI.NumberTheory.Transcendence.Schanuel.MovingFlags
open MarkedSystems Puiseux HodgeBounds SchwarzBounds DigitWindows LimitStates Filter _root_.Topology
open OAI.NumberTheory.Transcendence.Schanuel.Circuit Arena

variable [Digit] [FullBand.Core] [StateSpace.CoreLaw]
    {T J : Type} [Finite J] {B : Batch ℕ} [B.VanishingBatch] {t : Therm} {k : LogScale B.U}

lemma uniform_tame (tr : B.Trace k)
    {cp : ∀ i, T → ComplexState (B.arena i) t J}
    (good : ∀ x : ℕ → T, BandFamily.Good (B := B) (fun i => cp i (x i)))
    {δ : ℝ} (hp : 0 < δ) :
    ∀ᶠ i in B.U, ∀ x : T, ∀ r : Region, Tame t.l t.u (δ * Real.log (k.height i))
      ((cp i x).restrict (r.all _)) := by
  cases isEmpty_or_nonempty T with
  | inl h => exact Eventually.of_forall fun _ x => (h.false x).elim
  | inr h =>
    have aux (z : ℕ → T × Region) :
        ∀ᶠ i in B.U, Tame t.l t.u (δ * Real.log (k.height i))
          ((cp i (z i).1).restrict ((z i).2.all _)) := by
      let r i := (z i).2.all (J × Bool)
      let f : ComplexBandFamily B t J := fun i => cp i (z i).1
      have live : (f.restrict r).Live := ((good fun i => (z i).1).shows.restrict r).live
      have caps : Raw.Caps t.l t.u (f.restrict r) :=
        Eventually.of_forall fun i => StateSpace.caps_restrict _ _
      exact (tame_iff tr).mpr ⟨caps,live⟩ δ hp
    have un := uniform (U := B.U) (fun _ (_ : T × Region) => True)
      (fun i z => Tame t.l t.u (δ * Real.log (k.height i)) ((cp i z.1).restrict (z.2.all _)))
      (fun z _ => aux z)
    exact un.mono fun i hi x r => hi (x,r) trivial

variable {V : Chapel} {I : Type} {a : ℕ → Hour V I} {u : Ultrafilter ℕ}
    {k : LogScale u} {v : EvaluationWindow a}

def Profiled (k : LogScale u) (t : Therm) (v : EvaluationWindow a) : Prop :=
  Nonempty (asBatch k v.arch).VanishingBatch ∧
  ∀ j, ∃ cp : ∀ i, (V.f j).P.Y → ComplexState (v.arch i) t (V.RankI j),
    (∀ x : ℕ → (V.f j).P.Y, BandFamily.Good (B := asBatch k v.arch) (fun i => cp i (x i))) ∧
    ∀ i r x, v.motifs i j r x = (cp i x).restrict (r.all _)

lemma Profiled.still (hv : Profiled k t v) (big : ∀ i, 2 ≤ k.height i)
    {δ : ℝ} (pos : 0 < δ) :
    ∀ᶠ i in u, ∀ c s θ, (v.sings t k.height c i s θ).Still t.width (δ * Real.log (k.height i)) := by
  obtain ⟨inst⟩ := hv.1
  have all : ∀ᶠ i in u, ∀ j x r, Tame t.l t.u (δ * Real.log (k.height i)) (v.motifs i j r x) := by
    rw [eventually_all]
    intro j
    obtain ⟨cp,good,eq⟩ := hv.2 j
    filter_upwards [uniform_tame (B := asBatch k v.arch) (trace_asScale k big) good pos] with i hi
    intro x r
    rw [eq]
    exact hi x r
  filter_upwards [all] with i hi
  intro c s θ j r g
  let p := v.pick i
  let z := sectorW (c * k.height i) θ
  let y := (a i).perch p j s (q z)
  have h := ((hi j y r).run (ccontraAdd (Word r) (g.code p s z y)).symm).shift (-t.l)
  rw [add_neg_cancel, ← sub_eq_add_neg] at h
  exact h

lemma Profiled.quiet (hv : Profiled k t v) (big : ∀ i, 2 ≤ k.height i)
    (d : ∀ i, Diagram V.RankI (a i).SectorChart) (c : ℝ) :
    Quiet u t.width k.height d (v.sings t k.height c) :=
  fun _ h => (hv.still big h).mono fun _ hi z _ => hi c z 0

lemma match_of_compared (big : ∀ i, 2 ≤ k.height i) (ht : 0 ≤ t.width)
    (s : Collection a) {w : EvaluationWindow a}
    (hv : Profiled k t v) (hw : Profiled k t w)
    (cmp : ∀ d : ∀ i, Diagram V.RankI (a i).SectorChart,
      (∀ᶠ i in u, ∃ n < tally k.height s i, d i = s.row n i) →
      Compared u t.width k.height d (v.sings t k.height s.fmt.C) (w.sings t k.height s.fmt.C)) :
    EvaluationWindow.Match k t s (tally k.height s) v w :=
  agrees (Eventually.of_forall fun i => one_lt_two.trans_le (big i)) ht
    (Eventually.of_forall (tally_fits k.height s))
    (fun d hd => ⟨hv.quiet big d _,hw.quiet big d _,cmp d hd⟩)

end AbsoluteHodge.Bridge.PP
