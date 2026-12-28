module
public import Bridge.ScreenPPReframe
public import Bridge.ScreenPPAdmit
import OAI.NumberTheory.Transcendence.PeriodBounds.FlagInterpolation.UltraproductFlags

/-! Read an arbitrary turn-dependent score from a chart grid. Equivariance is automatic and the input uses only the flag before band restriction. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.PP
open OAI.NumberTheory.Transcendence PeriodBounds Schanuel.MovingFlags
open HodgeBounds SchwarzBounds DigitWindows LimitStates Filter Matrix FlagInterpolation MarkedSystems
open Schanuel.Circuit Arena Puiseux IteratedPeriods
open scoped Alphabet Topology

variable [Digit] [FullBand.Core] {S : Scale ℕ} {k : LogScale S.U} {N : ℕ}
    {V : Chapel} {Z : Type} {a : ℕ → Hour V Z} {lo hi C : ℝ}
    {O : Type*} {E : ArchCharts V} {G : O → ∀ z, ChartGrid a k N z}

def Tempered (k : LogScale S.U) {I : Type} [Fintype I] [DecidableEq I]
    (wt : I → ℤ) (B : ℕ → MumfordTate.Spec.Pairing I) (F : ℕ → Tape ℂ I) : Prop :=
  ∀ (d : ℕ → I → ℤ) (g : ℕ → Matrix I I ℂ),
    (∀ᶠ i in S.U, PolarizedFlagFrame (B i) (F i) (d i) (g i)) →
      ControlledFrame k wt (matrixGerm S.U g)

namespace Device
local notation "D" => fun m z => ChartGrid.device (G m z) E hi

lemma grid_shows (w : World (D) lo) (j : V.J) (h : (E j).Plays N)
    (y : ℕ → (V.f j).P.Y) (wt : V.RankI j → ℤ)
    (u : Tempered (S := S) k wt ((E j).B ∘ y) ((E j).F ∘ y))
    (R : ℕ → Region) [S.Brief R] :
    Raw.Shows (B := w.tint.B) (fun i => w.dev.marks i j (R i) (y i))
      (w.tint.obj R (.one wt (fuse S.U ((E j).F ∘ y)))).val := by
  obtain ⟨m,he⟩ := w.chosen
  have hg : Grid.Core (G m w.z).gauge k N (G m w.z).speed w.tint.W := by
    change Grid.Core _ _ _ _ w.dev.W
    rw [he]
    exact (G m w.z).grid.toCore
  have eq (i) : w.dev.marks i j (R i) (y i) = (E j).deposit w.tint.W i (R i) (y i) := by
    change _ = (E j).deposit w.dev.W i (R i) (y i)
    rw [he]
    rfl
  simp_rw [eq]
  exact normalized w.tint h hg y wt (fun q g hf => u q g (Eventually.of_forall hf)) R

lemma world_turn (w : World (D) lo) (j : V.J) (h : (E j).Plays N) :
    ∀ᶠ i in S.U, ∀ R : Region, Equivariant (w.dev.marks i) j R := by
  obtain ⟨m,he⟩ := w.chosen
  rw [he]
  exact grid_turn (G m w.z) j h

set_option maxHeartbeats 800000 in
theorem chart_border (j : V.J) (plays : (E j).Plays N)
    (x : Rotations (D) lo C → Score S (V.RankI j))
    (tr : S.Trace k) (hc : 0 < C) (hl : 0 < lo) (h : HeightSpread S.U a)
    (b : ∀ i n, (a i).SectorChart j n)
    (Y : ∀ _ : Rotations (D) lo C, ℕ → (V.f j).P.Y)
    (frame : ∀ p, Tempered (S := S) k (x p).wt ((E j).B ∘ Y p) ((E j).F ∘ Y p))
    (state : ∀ p : Rotations (D) lo C, p.1.tint.L.state (x p).pack = p.1.tint.L.state
      (.one (x p).wt (fuse S.U ((E j).F ∘ Y p))))
    (send : ∀ p : Rotations (D) lo C, ∀ᶠ i in S.U,
      let z := sectorW (C * k.height i) (p.2.θ i)
      (a i).At (p.1.dev.pick i) j (p.2.s i) (q z) (Y p i) ∧
      ∀ n, (b i n).Sends (p.1.dev.pick i) (p.2.s i) z (Y p i)
        (GeneralLinearGroup.map (PadicInt.toZModPow n) ((x p).g i))) :
    Border x := by
  refine ⟨0,?_⟩
  intro r _ _ _ _
  obtain ⟨m,ok⟩ := staged_height h
  refine .base (.seed (fun i => b i (r i).len) ?_)
  intro p
  have showing := grid_shows p.1 j plays (Y p) (x p).wt (frame p) r
  have eq : (p.1.tint.obj r (x p).pack).val =
      (p.1.tint.obj r (.one (x p).wt (fuse S.U ((E j).F ∘ Y p)))).val :=
    congrArg (fun c => c.onBand r) (state p)
  rw [← eq] at showing
  apply (Raw.Shows.run showing (fun i => relay (r i) ((x p).g i))).congr_eventually
  filter_upwards [send p,world_turn p.1 j plays,ok,inside_stage (D) tr hc hl m p.2] with i hs hm ha hu
  let z := sectorW (C * k.height i) (p.2.θ i)
  change run (relay (r i) ((x p).g i)).toEquiv (p.1.dev.marks i j (r i) (Y p i)) =
    (p.1.dev.arch i).shift ((a i).notesAt Therm.front (p.1.dev.marks i) (p.1.dev.pick i) (p.2.s i)
      z j (r i) (b i (r i).len)) Therm.front.l
  have ec := code_eq _ ha hu hs.1 (hs.2 (r i).len)
  rw [independent (hm (r i)) ha _ _ hu hs.1,Hour.noteAt,Arena.shift_shift,neg_add_cancel,Arena.shift_zero]
  change (b i (r i).len).code (p.1.dev.pick i) (p.2.s i) z (Y p i) = _ at ec
  rw [ec]
  rfl

end Device
end AbsoluteHodge.Bridge.PP
