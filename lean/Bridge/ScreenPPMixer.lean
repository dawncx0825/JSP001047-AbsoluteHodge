module
public import Bridge.ScreenPPPool

/-! Interpolate meets and joins of constant length. Fill their graded
boundary values, propagate the inequalities by the maximum principle,
and use equality of lengths to identify the resulting objects. -/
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

lemma boundary_order (hr : ∀ i, 0 ≤ R i)
    (hp : ∀ i, Pool l u (R i) (p i)) (hq : ∀ i, Pool l u (R i) (q i))
    (xp : ∀ w : Ω → ℂ, (∀ᶠ i in B.U, ‖w i‖ ≤ R i) →
      Raw.Shows (fun i => p i (w i)) (x w))
    (yq : ∀ w : Ω → ℂ, (∀ᶠ i in B.U, ‖w i‖ ≤ R i) →
      Raw.Shows (fun i => q i (w i)) (y w))
    (le : ∀ w : Ω → ℂ, (∀ i, ‖w i‖ = R i) → x w ≤ y w)
    {z : Ω → ℂ} (hz : ∀ᶠ i in B.U, ‖z i‖ ≤ R i) :
    x z ≤ y z := by
  rw [(xp z hz).le_iff (yq z hz)]
  apply defect_boundary (B := B) hr hq hp _ _ hz
  intro w hw
  have ev : ∀ᶠ i in B.U, ‖w i‖ ≤ R i := .of_forall fun i => (hw i).le
  exact ((xp w ev).le_iff (yq w ev)).mp (le w hw)

lemma between (hr : ∀ i, 0 ≤ R i)
    (hp : ∀ i, Pool l u (R i) (p i))
    (xp : ∀ w : Ω → ℂ, (∀ i, ‖w i‖ = R i) → Raw.Shows (fun i => p i (w i)) (x w))
    (hx : Level R x) :
    ∃ x' : (Ω → ℂ) → Obj B X, (∀ w : Ω → ℂ, (∀ i, ‖w i‖ = R i) → x' w = x w) ∧
      ∀ z : Ω → ℂ, (∀ᶠ i in B.U, ‖z i‖ ≤ R i) →
        Raw.Shows (fun i => p i (z i)) (x' z) ∧ (x' z).length = (x z).length := by
  let a (z : Ω → ℂ) : Raw B X := fun i => p i (z i)
  refine ⟨fun z => (a z).obj,fun w hw => (xp w hw).2,?_⟩
  intro z hz
  have live : (a z).Live := live_boundary (B := B) hr hp (fun w hw => (xp w hw).1) hz
  refine ⟨live.shows,live.shows.length_eq.symm.trans ?_⟩
  apply length_boundary (B := B) hr (fun i => (hp i).1) _ hz
  intro w hw
  exact (xp w hw).length_eq.trans (hx w z (.of_forall fun i => (hw i).le) hz)

private lemma low_pool {Y : Type} [Alphabet Y] [AddCommGroup Y]
    {A : Arena} {r : ℝ} {f g : ℂ → A Y} (hr : 0 ≤ r) (hlu : l ≤ u)
    (hf : Pool l u r f) (hg : Pool l u r g) :
    ∃ a : ℂ → A Y, Pool l u r a ∧ ∀ z, ‖z‖ = r → a z = Arena.lowOut (f z) (g z) := by
  have cont := (hf.1.map₂ hg.1 PreservesInterpolation.wMap_pack).continuousOn
  have lip : LipschitzWith 1 (Arena.gradeQ (diffChart Y) (A := A)) :=
    LipschitzWith.mk_one (Arena.dist_gradeQ _)
  refine fill_pool hr hlu (lip.continuous.comp_continuousOn cont) ?_
  intro z hz
  have inside := mem_closedBall_zero_iff.mpr hz.le
  exact ((hf.2 z inside).pack (hg.2 z inside)).gradeQ GoodChart.diff

lemma mix_inf (hr : ∀ i, 0 ≤ R i) (hlu : l ≤ u)
    (hx : FillsOn l u R x) (hy : FillsOn l u R y)
    (h : Level R (x ⊓ y)) : FillsOn l u R (x ⊓ y) := by
  obtain ⟨p,hp,xp⟩ := hx
  obtain ⟨q,hq,yq⟩ := hy
  have fill (i : Ω) := low_pool (hr i) hlu (hp i) (hq i)
  choose g hg eq using fill
  have bdry (w : Ω → ℂ) (hw : ∀ i, ‖w i‖ = R i) :
      Raw.Shows (fun i => g i (w i)) ((x ⊓ y) w) := by
    have ev : ∀ᶠ i in B.U, ‖w i‖ ≤ R i := .of_forall fun i => (hw i).le
    simp_rw [fun i => eq i _ (hw i)]
    exact (xp w ev).inf (yq w ev)
  obtain ⟨a,ha,ap⟩ := between hr hg bdry h
  have showA := fun w hw => (ap w hw).1
  refine ⟨g,hg,fun z hz => ?_⟩
  have le : a z ≤ (x ⊓ y) z :=
    le_inf (boundary_order hr hg hp showA xp (fun w hw => (ha w hw).trans_le inf_le_left) hz)
      (boundary_order hr hg hq showA yq (fun w hw => (ha w hw).trans_le inf_le_right) hz)
  rw [← Obj.eq_of_length_le le (ap z hz).2.ge]
  exact showA z hz

private lemma high_pool {Y : Type} [Alphabet Y] [AddCommGroup Y]
    {A : Arena} {r : ℝ} {f g : ℂ → A Y} (hr : 0 ≤ r) (hlu : l ≤ u)
    (hf : Pool l u r f) (hg : Pool l u r g) :
    ∃ a : ℂ → A Y, Pool l u r a ∧ ∀ z, ‖z‖ = r → a z = Arena.highOut (f z) (g z) := by
  have cont := (hf.1.map₂ hg.1 PreservesInterpolation.wMap_pack).continuousOn
  have lip : LipschitzWith 1 (Arena.gradeK (diffChart Y) (A := A)) :=
    LipschitzWith.mk_one (Arena.dist_gradeK _)
  refine fill_pool hr hlu (lip.continuous.comp_continuousOn cont) ?_
  intro z hz
  have inside := mem_closedBall_zero_iff.mpr hz.le
  exact ((hf.2 z inside).pack (hg.2 z inside)).gradeK GoodChart.diff

lemma mix_sup (hr : ∀ i, 0 ≤ R i) (hlu : l ≤ u)
    (hx : FillsOn l u R x) (hy : FillsOn l u R y)
    (h : Level R (x ⊔ y)) : FillsOn l u R (x ⊔ y) := by
  obtain ⟨p,hp,xp⟩ := hx
  obtain ⟨q,hq,yq⟩ := hy
  have fill (i : Ω) := high_pool (hr i) hlu (hp i) (hq i)
  choose g hg eq using fill
  have bdry (w : Ω → ℂ) (hw : ∀ i, ‖w i‖ = R i) :
      Raw.Shows (fun i => g i (w i)) ((x ⊔ y) w) := by
    have ev : ∀ᶠ i in B.U, ‖w i‖ ≤ R i := .of_forall fun i => (hw i).le
    simp_rw [fun i => eq i _ (hw i)]
    exact (xp w ev).sup (yq w ev)
  obtain ⟨a,ha,ap⟩ := between hr hg bdry h
  have showA := fun w hw => (ap w hw).1
  refine ⟨g,hg,fun z hz => ?_⟩
  have le : (x ⊔ y) z ≤ a z :=
    sup_le (boundary_order hr hp hg xp showA (fun w hw => le_sup_left.trans_eq (ha w hw).symm) hz)
      (boundary_order hr hq hg yq showA (fun w hw => le_sup_right.trans_eq (ha w hw).symm) hz)
  rw [Obj.eq_of_length_le le (ap z hz).2.le]
  exact showA z hz

omit [Digit] [Arena.Facts] in
theorem mixer : Mixer := by
  let := Arena.Facts.holds
  refine ⟨Arena.Facts.holds,?_⟩
  intro _ _ _ _ _ _ _ _ _ _ _ hr hlu hx hy
  exact ⟨mix_inf hr hlu hx hy,mix_sup hr hlu hx hy⟩

end AbsoluteHodge.Bridge.PP
