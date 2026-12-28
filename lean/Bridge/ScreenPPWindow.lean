module
public import Bridge.ScreenPPMixer
public import OAI.NumberTheory.Transcendence.PeriodBounds.FullBand.Nesting

/-! Boundary comparison for quotient and kernel gradings. If restriction preserves interval length, a filled disk remains interpolable in the smaller window. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.PP
open OAI.NumberTheory.Transcendence.PeriodBounds
open OAI.NumberTheory.Transcendence.Schanuel.CAT
open OAI.NumberTheory.Transcendence.Schanuel.Circuit
open Filter Metric LimitStates FlagInterpolation FlagInterpolation.TransverseCharts
open scoped Alphabet

variable [Digit] [Arena.Facts] {Ω : Type} {B : Batch Ω} {X : Ω → Type}
    [∀ i, Alphabet (X i)] [∀ i, AddCommGroup (X i)]
    {R : Ω → ℝ} {x y : (Ω → ℂ) → Obj B X} {l u : ℝ}
    {p q : ∀ i, ℂ → B.arena i (X i)}
    {Y : Ω → Type} [∀ i, Alphabet (Y i)] [∀ i, AddCommGroup (Y i)]

lemma boundary_map {f : ∀ i, X i → Y i} (hf : B.QuasiAdditive f)
    {a : (Ω → ℂ) → Obj B Y} (hr : ∀ i, 0 ≤ R i)
    (hx : FillsOn l u R x) (ha : FillsOn l u R a)
    (m : ∀ w : Ω → ℂ, (∀ i, ‖w i‖ = R i) → Obj.Map f (x w) (a w))
    {z : Ω → ℂ} (hz : ∀ᶠ i in B.U, ‖z i‖ ≤ R i) :
    Obj.Map f (x z) (a z) := by
  obtain ⟨p,hp,xp⟩ := hx
  obtain ⟨q,hq,aq⟩ := ha
  have sub i := (hp i).1.psh₂ (P := Arena.defect (f i)) (hq i).1
    (Arena.continuous_defect _) (Arena.defect_wCenter _)
  obtain ⟨w,hw,le⟩ := peak_eval (S := B.toScale) hr sub hz
  have ev : ∀ᶠ i in B.U, ‖w i‖ ≤ R i := .of_forall fun i => (hw i).le
  apply Obj.map_of_nonpos hf
  rw [← (xp z hz).defect_eq (aq z hz) hf]
  exact le.trans_eq (((xp w ev).defect_eq (aq w ev) hf).trans (m w hw).vanishes)

variable {Q K : Ω → Type} [∀ i, Alphabet (Q i)] [∀ i, AddCommGroup (Q i)]
    [∀ i, Alphabet (K i)] [∀ i, AddCommGroup (K i)]
    {e : ∀ i, X i ≃ Q i × K i}

lemma plays_gradeQ (hr : ∀ i, 0 ≤ R i) (hlu : l ≤ u)
    (he : Tile e) (hx : FillsOn l u R x)
    (h : Level R (fun z => (x z).gradeQ e)) :
    FillsOn l u R (fun z => (x z).gradeQ e) := by
  obtain ⟨p,hp,xp⟩ := hx
  have fill (i : Ω) :
      ∃ g : ℂ → B.arena i (Q i), Pool l u (R i) g ∧
        ∀ z, ‖z‖ = R i → g z = Arena.gradeQ (e i) (p i z) := by
    have lip : LipschitzWith 1 (Arena.gradeQ (e i) (A := B.arena i)) :=
      LipschitzWith.mk_one (Arena.dist_gradeQ _)
    refine fill_pool (hr i) hlu (lip.continuous.comp_continuousOn (hp i).1.continuousOn) ?_
    intro z hz
    exact ((hp i).2 _ (mem_closedBall_zero_iff.mpr hz.le)).gradeQ (he i)
  choose g hg eq using fill
  have bdry (w : Ω → ℂ) (hw : ∀ i, ‖w i‖ = R i) :
      Raw.Shows (fun i => g i (w i)) ((x w).gradeQ e) := by
    have ev : ∀ᶠ i in B.U, ‖w i‖ ≤ R i := .of_forall fun i => (hw i).le
    simp_rw [fun i => eq i _ (hw i)]
    exact (xp w ev).gradeQ he
  obtain ⟨a,ha,ap⟩ := between hr hg bdry h
  have hx : FillsOn l u R x := ⟨p,hp,xp⟩
  have fa : FillsOn l u R a := ⟨g,hg,fun w hw => (ap w hw).1⟩
  refine ⟨g,hg,fun z hz => ?_⟩
  have le : a z ≤ (x z).gradeQ e := by
    apply (Obj.le_gradeQ he).mpr
    apply boundary_map (he.quasi_proj B) hr hx fa _ hz
    intro w hw
    rw [ha w hw]
    exact Obj.map_proj he _
  dsimp only
  rw [← Obj.eq_of_length_le le (ap z hz).2.ge]
  exact (ap z hz).1

lemma plays_gradeK (hr : ∀ i, 0 ≤ R i) (hlu : l ≤ u)
    (he : Tile e) (hx : FillsOn l u R x)
    (h : Level R (fun z => (x z).gradeK e)) :
    FillsOn l u R (fun z => (x z).gradeK e) := by
  obtain ⟨p,hp,xp⟩ := hx
  have fill (i : Ω) :
      ∃ g : ℂ → B.arena i (K i), Pool l u (R i) g ∧
        ∀ z, ‖z‖ = R i → g z = Arena.gradeK (e i) (p i z) := by
    have lip : LipschitzWith 1 (Arena.gradeK (e i) (A := B.arena i)) :=
      LipschitzWith.mk_one (Arena.dist_gradeK _)
    refine fill_pool (hr i) hlu (lip.continuous.comp_continuousOn (hp i).1.continuousOn) ?_
    intro z hz
    exact ((hp i).2 _ (mem_closedBall_zero_iff.mpr hz.le)).gradeK (he i)
  choose g hg eq using fill
  have bdry (w : Ω → ℂ) (hw : ∀ i, ‖w i‖ = R i) :
      Raw.Shows (fun i => g i (w i)) ((x w).gradeK e) := by
    have ev : ∀ᶠ i in B.U, ‖w i‖ ≤ R i := .of_forall fun i => (hw i).le
    simp_rw [fun i => eq i _ (hw i)]
    exact (xp w ev).gradeK he
  obtain ⟨a,ha,ap⟩ := between hr hg bdry h
  have hx : FillsOn l u R x := ⟨p,hp,xp⟩
  have fa : FillsOn l u R a := ⟨g,hg,fun w hw => (ap w hw).1⟩
  refine ⟨g,hg,fun z hz => ?_⟩
  have le : (x z).gradeK e ≤ a z := by
    apply (Obj.gradeK_le he).mpr
    apply boundary_map (he.quasi_incl B) hr fa hx _ hz
    intro w hw
    rw [ha w hw]
    exact Obj.map_incl he _
  dsimp only
  rw [Obj.eq_of_length_le le (ap z hz).2.le]
  exact (ap z hz).1

variable {L M : Ω → Type} [∀ i, Alphabet (L i)] [∀ i, AddCommGroup (L i)]
    [∀ i, Alphabet (M i)] [∀ i, AddCommGroup (M i)]
    {f : ∀ i, K i ≃ L i × M i} {a b : Obj B X}

lemma plays_cuts (hr : ∀ i, 0 ≤ R i) (hlu : l ≤ u)
    (he : Tile e) (hf : Tile f) (hx : FillsOn l u R x)
    (hl : Level R x) (hab : a ≤ b)
    (between : ∀ z : Ω → ℂ, (∀ᶠ i in B.U, ‖z i‖ ≤ R i) → x z ∈ Set.Icc a b)
    (hy : Retains (Obj.gradeQ f ∘ Obj.gradeK e) a b) :
    FillsOn l u R (fun z => ((x z).gradeK e).gradeQ f) := by
  have q := Obj.joint_gradeQ (B := B) hf
  have k := Obj.joint_gradeK (B := B) he
  have total := q.comp k
  have hk := ((q.length_eq_comp_iff k hab).mp hy).1
  refine plays_gradeQ hr hlu hf (plays_gradeK hr hlu he hx ?_) ?_
  · intro z w hz hw
    exact sub_eq_zero.mp ((k.length_sub hk (between z hz) (between w hw)).trans
      (sub_eq_zero.mpr (hl z w hz hw)))
  · intro z w hz hw
    exact sub_eq_zero.mp ((total.length_sub hy (between z hz) (between w hw)).trans
      (sub_eq_zero.mpr (hl z w hz hw)))

open DigitWindows

lemma plays_window {I : Type} [Finite I] {U V : Ω → DigitBand I}
    {A C : MDeck B U} {y : (Ω → ℂ) → MDeck B U}
    (hr : ∀ i, 0 ≤ R i) (hlu : l ≤ u) (le : ∀ i, V i ≤ U i)
    (hy : FillsOn l u R y) (hl : Level R y) (hac : A ≤ C)
    (between : ∀ z : Ω → ℂ, (∀ᶠ i in B.U, ‖z i‖ ≤ R i) → y z ∈ Set.Icc A C)
    (h : Retains (Obj.window V) A C) :
    FillsOn l u R (fun z => (y z).window V) := by
  let e i := (U i).cut (V i).lo
  let f i := DigitBand.finish (le i)
  simp only [Retains,Obj.window,Obj.highBits_grade e,Obj.lowBits_grade f] at h ⊢
  exact plays_cuts hr hlu (fun i => (e i).good) (fun i => (f i).good) hy hl hac between h

lemma window_of_rim {I : Type} [Finite I] {U V : Ω → DigitBand I}
    {A C : MDeck B U} {y : (Ω → ℂ) → MDeck B U} {p : ∀ i, ℂ → B.arena i (Labels (U i))}
    (hr : ∀ i, 0 ≤ R i) (le : ∀ i, V i ≤ U i)
    (ha : Obj.Band l u A) (hc : Obj.Band l u C) (hac : A ≤ C)
    (h : Retains (Obj.window V) A C) (hp : ∀ i, Pool l u (R i) (p i))
    (hl : Level R y) (bp : ∀ w : Ω → ℂ, (∀ i, ‖w i‖ = R i) →
      Raw.Shows (fun i => p i (w i)) (y w) ∧ y w ∈ Set.Icc A C) :
    FillsOn l u R (fun z => (Raw.obj (B := B) (fun i => p i (z i))).window V) := by
  have aux (a : MDeck B U) (b : Obj.Band l u a) :
      FillsOn l u R (fun _ => a) := by
    obtain ⟨f,hf,cap⟩ := b.exists_caps
    exact ⟨fun i _ => f i,fun i => ⟨WHolo.const ..,fun _ _ => cap i⟩,fun _ _ => hf⟩
  obtain ⟨v,hv,showV⟩ := between hr hp (fun w hw => (bp w hw).1) hl
  have fv : FillsOn l u R v := ⟨p,hp,fun z hz => (showV z hz).1⟩
  have level : Level R v := fun z w hz hw =>
    (showV z hz).2.trans ((hl z w hz hw).trans (showV w hw).2.symm)
  have inside (z : Ω → ℂ) (hz : ∀ᶠ i in B.U, ‖z i‖ ≤ R i) : v z ∈ Set.Icc A C := by
    constructor
    · apply Obj.le_of_map_id
      apply boundary_map .id hr fv (aux A ha) _ hz
      exact fun w hw => Obj.map_of_le ((bp w hw).2.1.trans_eq (hv w hw).symm)
    · apply Obj.le_of_map_id
      apply boundary_map .id hr (aux C hc) fv _ hz
      exact fun w hw => Obj.map_of_le ((hv w hw).trans_le (bp w hw).2.2)
  obtain ⟨g,hg,showG⟩ := plays_window hr ha.ordered le fv level hac inside h
  refine ⟨g,hg,fun z hz => ?_⟩
  dsimp only
  rw [(showV z hz).1.eq]
  exact showG z hz

end AbsoluteHodge.Bridge.PP
