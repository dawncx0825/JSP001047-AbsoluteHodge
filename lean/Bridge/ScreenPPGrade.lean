module
public import Bridge.ScreenPPCenter
public import OAI.NumberTheory.Transcendence.PeriodBounds.ArithmeticOrbits.Dyadic.MarkEstimates
import OAI.NumberTheory.Transcendence.PeriodBounds.ArithmeticOrbits.Dyadic.Matrices
import OAI.NumberTheory.Transcendence.PeriodBounds.FlagInterpolation.ScaleBounds

/-! Grading commutes with the actual p-adic relabeling of the wires. Hence
computations on arbitrarily wide symmetric bands suffice for every bounded
band, including bands of vanishing macroscopic width. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.PP
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.PeriodBounds
open OAI.NumberTheory.Transcendence.Schanuel.MovingFlags
open HodgeBounds SchwarzBounds DigitWindows LimitStates Filter _root_.Topology
open Matrix FlagInterpolation

variable [Digit] {S : Scale ℕ} {k : LogScale S.U} {N : ℕ}
    {n : Type} [Fintype n] [DecidableEq n]
    {r R : ℕ → Region} [S.Brief r] [S.Brief R]

lemma relay_forward (K : Region) (g : GL n ℤ_[Digit.val]) :
    (relay K g).toAddMonoidHom = copP K g.valᵀ := by
  have inv : (relay K g⁻¹).symm = relay K g := by
    ext1 x
    change ccontra (Word K) (GeneralLinearGroup.map (PadicInt.toZModPow K.len) g⁻¹) x =
      (ccontra (Word K) (GeneralLinearGroup.map (PadicInt.toZModPow K.len) g))⁻¹ x
    rw [map_inv,map_inv]
  simpa only [inv,inv_inv] using relay_symm K g⁻¹

lemma pane_run (T : LabelOperators S) (a : T.Obj (fun i => CTag n (R i)))
    (g : ℕ → GL n ℤ_[Digit.val]) :
    T.pane r (T.run (fun i => relay (R i) (g i)) a) =
      T.run (fun i => relay (r i) (g i)) (T.pane r a) := by
  have forward := T.arrow_run (fun i => relay (R i) (g i)) a
  have backward := T.arrow_run_symm (fun i => relay (R i) (g i)) a
  simp only [relay_forward,copP] at forward
  simp only [relay_symm,copP] at backward
  have f := forward.pane_opP (K := r)
  have g' := backward.pane_opP (K := r)
  have hf := T.arrow_run (fun i => relay (r i) (g i)) (T.pane r a)
  have hg := T.arrow_run_symm (fun i => relay (r i) (g i)) (T.pane r a)
  simp only [relay_forward,copP] at hf
  simp only [relay_symm,copP] at hg
  apply le_antisymm
  · apply T.arrow_id_iff.mp
    apply (f.comp hg).congr
    intro i
    rw [← copP,← copP,← copP_mul,← transpose_mul,Units.inv_mul,transpose_one,copP_one]
  · apply T.arrow_id_iff.mp
    apply (hf.comp g').congr
    intro i
    rw [← copP,← copP,← copP_mul,← transpose_mul,Units.inv_mul,transpose_one,copP_one]

variable [FullBand.Nesting]
lemma pane_reading (t : Tint S k N) (x : Score S n) (h : r ≤ᶠ[S.U] R) :
    t.C.pane r (t.reading x R) = t.reading x r := by
  rw [Tint.reading,pane_run,t.pane_obj h,Tint.reading]

variable {J : Type} {I : J → Type} [∀ j, Finite (I j)] {T : ℕ → J → ℕ → Type}
    {Γ : Type 2} {L : Lineup S k I T Γ}

omit [DecidableEq n] in
lemma post_pane {a : ∀ g, (L.C g).Obj (fun i => CTag n (R i))} (h : L.Post a) :
    L.Post (fun g => (L.C g).pane r (a g)) := by
  let m := fun i => (R i).high (r i).lo
  have bottom : L.Post (fun g => (⊥ : (L.C g).Obj (fun i => CTag n (m i)))) :=
    .base (Lineup.after_of_constant (.base (.cold (Few.tag ..))))
  have top : L.Post (fun g => (⊤ : (L.C g).Obj (fun i => CTag n (r i)))) :=
    .base (Lineup.after_of_constant (.base (.hot (Few.tag ..))))
  exact (h.back (fun i => rise _ (m i) (R i)) bottom).forward (fun i => fall _ (m i) (r i)) top

namespace Device
variable {V : Chapel} {Z : Type} {a : ℕ → Hour V Z} {lo hi C : ℝ}
    {O : Type*} (D : O → ∀ z, Device a k N hi z) (x : Output a S n)

lemma computable_of_wide (tr : S.Trace k)
    {B : ℝ} (hw : ∀ R : ℕ → Region, ∀ [S.Brief R] {u : ℝ}, B ≤ u → S.Box R (-u) u →
      (staging D lo C).Post (fun w => w.tint.reading (w.output x) R)) :
    Computable D x lo C := by
  intro r _ l h box
  obtain ⟨u,hu⟩ := exists_gt (max (max B 0) (max (-l) h))
  have pos : 0 < u := ((le_max_right ..).trans (le_max_left ..)).trans_lt hu
  have broad := tr.macro_box (show -u ≤ u by linarith)
  let : S.Brief (Region.macro k (-u) u) := broad.narrow_word
  have contain := box.eventually_le broad
    (neg_lt.mp (((le_max_left ..).trans (le_max_right ..)).trans_lt hu))
    (((le_max_right ..).trans (le_max_right ..)).trans_lt hu)
  have post := hw _ (((le_max_left ..).trans (le_max_left ..)).trans hu.le) broad
  exact (post_pane (r := r) post).congr fun w => pane_reading w.tint (w.output x) contain

theorem computable_of_circles (tr : S.Trace k) {M : ℕ} {B : ℝ}
    (A : World D lo → ℕ → ℂ → Tape ℂ n)
    (scene : ∀ w, Scene S.U N (A w))
    (eq : ∀ w, fuse S.U (fun i => A w i 0) = (w.output x).F)
    (hg : ∀ w : World D lo, Fits N (w.output x).G)
    (weight : ∀ w : World D lo, InScale M (w.output x).wt)
    (moves : ∀ w : World D lo, w.tint.L.Slides k N)
    (pre : ∀ R : ℕ → Region, ∀ [S.Brief R] {u : ℝ}, B ≤ u → S.Box R (-u) u →
      (staging D lo C).Pre (fun p =>
        p.1.tint.reading (slice (p.1.output x) (A p.1) p.2.s) R)) :
    Computable D x lo C := by
  refine computable_of_wide D x tr (B := max B (horizon N M)) ?_
  intro R _ u hu box
  obtain ⟨hb,hw⟩ := max_le_iff.mp hu
  refine post_of_scene D x R tr A scene eq hg moves ?_ (pre R hb box)
  intro w
  exact ⟨M,weight w,wide_box box (neg_le_neg hw) hw⟩

end Device
end AbsoluteHodge.Bridge.PP
