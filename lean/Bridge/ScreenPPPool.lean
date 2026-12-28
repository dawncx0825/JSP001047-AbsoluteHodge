module
public import OAI.NumberTheory.Transcendence.PeriodBounds.FlagInterpolation.Interpolation.Interpolants
public import OAI.NumberTheory.Transcendence.PeriodBounds.Entropy.Center
public import OAI.NumberTheory.Transcendence.PeriodBounds.Arena.CalculusProofs

/-! Extend continuous boundary values to a disk and transport caps by the
maximum principle. Separate maxima for the two signs of the length and
for each defect recover the corresponding limit identities everywhere. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.PP
open OAI.NumberTheory.Transcendence.PeriodBounds
open OAI.NumberTheory.Transcendence.Schanuel.CAT
open OAI.NumberTheory.Transcendence.Schanuel.Circuit
open OAI.Analysis.Harmonic
open Filter Metric LimitStates FlagInterpolation FlagInterpolation.TransverseCharts
open scoped Alphabet

lemma peak {r : ℝ} (hr : 0 ≤ r) {f : ℂ → ℝ} (h : Subharmonic f (closedBall 0 r))
    {z : ℂ} (hz : ‖z‖ ≤ r) : ∃ w : ℂ, ‖w‖ = r ∧ f z ≤ f w := by
  rcases hr.eq_or_lt with rfl|hr
  · exact ⟨z,le_antisymm hz (norm_nonneg _),le_rfl⟩
  have hs : (sphere (0:ℂ) r).Nonempty := ⟨(r:ℂ), by
    simp [Complex.norm_real,abs_of_pos hr]⟩
  obtain ⟨w,hw,m⟩ := (isCompact_sphere (0:ℂ) r).exists_isMaxOn hs
    (h.continuousOn.mono sphere_subset_closedBall)
  exact ⟨w,mem_sphere_zero_iff_norm.mp hw,
    h.le_const_closedBall hr (fun _ hi => m hi) _ (mem_closedBall_zero_iff.mpr hz)⟩

lemma extend_boundary {Y : Type 1} [MetricSpace Y] [WSpace Y] [DiskSpace Y]
    {r : ℝ} (hr : 0 ≤ r) {f : ℂ → Y} (h : ContinuousOn f (closedBall 0 r)) :
    ∃ g : ℂ → Y, WHolo g (closedBall 0 r) ∧ ∀ z, ‖z‖ = r → g z = f z := by
  rcases hr.eq_or_lt with rfl|hr
  · exact ⟨fun _ => f 0,WHolo.const ..,fun z hz => by rw [norm_eq_zero.mp hz]⟩
  let u : C(Circle,Y) := ⟨fun z => f (r * (z : ℂ)),
    h.comp_continuous (show Continuous (fun z : Circle => (r:ℂ) * z) by fun_prop)
      (fun z => by simp [mem_closedBall,Complex.norm_real,abs_of_pos hr])⟩
  have norm (z : ℂ) : ‖z / r‖ = ‖z‖ / r := by
    rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hr]
  refine ⟨fun z => fill u (z / r), (wholo_fill u).comp (g := fun z => z / r)
    (by fun_prop) (by fun_prop) ?_,?_⟩
  · intro z hz
    rw [mem_closedBall_zero_iff] at hz ⊢
    rw [norm,div_le_iff₀ hr,one_mul]
    exact hz
  · intro z hz
    let w : Circle := ⟨z / r,mem_sphere_zero_iff_norm.mpr
      (by rw [norm,hz,div_self hr.ne'])⟩
    refine (fill_circle u w).trans ?_
    change f (r * (z / r)) = _
    rw [mul_div_cancel₀ _ (by exact_mod_cast hr.ne')]

variable [Digit] {A : Arena} {X : Type} [Alphabet X] [AddCommGroup X] {l u r : ℝ}

lemma pool_of_boundary (hr : 0 ≤ r) (hlu : l ≤ u) {g : ℂ → A X}
    (h : WHolo g (closedBall 0 r)) (hc : ∀ z, ‖z‖ = r → Arena.Caps l u (g z)) :
    Pool l u r g := by
  refine ⟨h,fun z hz => ⟨hlu,?_,?_⟩⟩
  · intro Y _ _ f
    have a := h.map₂ (WHolo.const (A.anchor Y l) _) PreservesInterpolation.wMap_pack
    have b := a.map (PreservesInterpolation.wMap_run (shear f))
    obtain ⟨w,hw,m⟩ := peak hr (b.psh_dist a) (mem_closedBall_zero_iff.mp hz)
    dsimp only [Function.comp_apply] at m
    rw [(hc w hw).lower f,dist_self] at m
    exact dist_le_zero.mp m
  · intro Y _ f
    have a := (WHolo.const (A.anchor Y u) _).map₂ h PreservesInterpolation.wMap_pack
    have b := a.map (PreservesInterpolation.wMap_run (shear f))
    obtain ⟨w,hw,m⟩ := peak hr (b.psh_dist a) (mem_closedBall_zero_iff.mp hz)
    dsimp only [Function.comp_apply] at m
    rw [(hc w hw).upper f,dist_self] at m
    exact dist_le_zero.mp m

lemma fill_pool (hr : 0 ≤ r) (hlu : l ≤ u) {f : ℂ → A X}
    (h : ContinuousOn f (closedBall 0 r)) (hc : ∀ z, ‖z‖ = r → Arena.Caps l u (f z)) :
    ∃ g : ℂ → A X, Pool l u r g ∧ ∀ z, ‖z‖ = r → g z = f z := by
  obtain ⟨g,hw,he⟩ := extend_boundary hr h
  exact ⟨g,pool_of_boundary hr hlu hw (fun z hz => by rw [he z hz]; exact hc z hz),he⟩

variable {Ω : Type} {B : Batch Ω} {R : Ω → ℝ}

omit [Digit] in
lemma peak_eval {S : Scale Ω} {f : Ω → ℂ → ℝ} (hr : ∀ i, 0 ≤ R i)
    (h : ∀ i, Subharmonic (f i) (closedBall 0 (R i))) {z : Ω → ℂ}
    (hz : ∀ᶠ i in S.U, ‖z i‖ ≤ R i) :
    ∃ w : Ω → ℂ, (∀ i, ‖w i‖ = R i) ∧
      S.eval (fun i => f i (z i)) ≤ S.eval (fun i => f i (w i)) := by
  have aux i : ∃ w : ℂ, ‖w‖ = R i ∧ (‖z i‖ ≤ R i → f i (z i) ≤ f i w) := by
    by_cases hi : ‖z i‖ ≤ R i
    · obtain ⟨w,hw,m⟩ := peak (hr i) (h i) hi
      exact ⟨w,hw,fun _ => m⟩
    · exact ⟨(R i : ℂ),by simp [Complex.norm_real,abs_of_nonneg (hr i)],fun e => False.elim (hi e)⟩
  choose w hw m using aux
  exact ⟨w,hw,S.eval_mono (hz.mono m)⟩

variable [Arena.Facts] {Y : Ω → Type} [∀ i, Alphabet (Y i)] [∀ i, AddCommGroup (Y i)]
  {p q : ∀ i, ℂ → B.arena i (Y i)}

lemma defect_boundary (hr : ∀ i, 0 ≤ R i)
    (hp : ∀ i, Pool l u (R i) (p i)) (hq : ∀ i, Pool l u (R i) (q i))
    (f : ∀ i, Y i → Y i)
    (zero : ∀ w : Ω → ℂ, (∀ i, ‖w i‖ = R i) →
      Raw.defect (B := B) f (fun i => p i (w i)) (fun i => q i (w i)) = 0)
    {z : Ω → ℂ} (hz : ∀ᶠ i in B.U, ‖z i‖ ≤ R i) :
    Raw.defect (B := B) f (fun i => p i (z i)) (fun i => q i (z i)) = 0 := by
  have sub i := (hp i).1.psh₂ (P := Arena.defect (f i)) (hq i).1
    (Arena.continuous_defect _) (Arena.defect_wCenter _)
  obtain ⟨w,hw,m⟩ := peak_eval (S := B.toScale) hr sub hz
  exact le_antisymm (m.trans_eq (zero w hw)) (Raw.defect_nonneg ..)

lemma live_boundary (hr : ∀ i, 0 ≤ R i)
    (hp : ∀ i, Pool l u (R i) (p i))
    (live : ∀ w : Ω → ℂ, (∀ i, ‖w i‖ = R i) → Raw.Live (B := B) (fun i => p i (w i)))
    {z : Ω → ℂ} (hz : ∀ᶠ i in B.U, ‖z i‖ ≤ R i) :
    Raw.Live (B := B) (fun i => p i (z i)) :=
  ⟨⟨l,u,hz.mono fun i hi => (hp i).2 _ (mem_closedBall_zero_iff.mpr hi)⟩,
    defect_boundary (B := B) hr hp hp _ (fun w hw => (live w hw).self_id) hz,
    defect_boundary (B := B) hr hp hp _ (fun w hw => (live w hw).self_neg) hz⟩

omit [Arena.Facts] [∀ i, Alphabet (Y i)] [∀ i, AddCommGroup (Y i)] in
lemma length_boundary (hr : ∀ i, 0 ≤ R i)
    (hp : ∀ i, WHolo (p i) (closedBall 0 (R i)))
    {c : Ht B.U}
    (eq : ∀ w : Ω → ℂ, (∀ i, ‖w i‖ = R i) → Raw.length (B := B) (fun i => p i (w i)) = c)
    {z : Ω → ℂ} (hz : ∀ᶠ i in B.U, ‖z i‖ ≤ R i) :
    Raw.length (B := B) (fun i => p i (z i)) = c := by
  have cont i := ((B.arena i).lipschitz_length (Y i)).continuous
  have len i := (hp i).psh (cont i) (fun v => (Arena.length_wCenter _ v).le)
  have neg i := (hp i).psh (P := fun x => -(B.arena i).length x) (cont i).neg
    (fun v => by rw [Arena.length_wCenter,MeasureTheory.integral_neg])
  obtain ⟨w,hw,m⟩ := peak_eval (S := B.toScale) hr len hz
  obtain ⟨v,hv,n⟩ := peak_eval (S := B.toScale) hr neg hz
  rw [Scale.eval_neg, Scale.eval_neg, neg_le_neg_iff] at n
  exact le_antisymm (m.trans_eq (eq w hw)) ((eq v hv).symm.trans_le n)

end AbsoluteHodge.Bridge.PP
