module
public import Bridge.OrbitFrame

/-! Subpower bounds without any uniform lower bound on the archimedean
singular values. An integral nonsingular minor has determinant of norm
at least one. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.OrbitFrame
open Matrix Filter Topology Isolate OrbitMinor
open OAI.NumberTheory.Transcendence.PeriodBounds.ArithmeticOrbits
variable {n m r : Type} {q : ℕ} {k : ℕ → ℝ}

theorem quiet_const (hk : Tendsto k atTop atTop) {R : Type} [Norm R] (z : R) :
    Quiet atTop k (fun _ => z) :=
  fun _ he => ((tendsto_rpow_atTop he).comp hk).eventually (eventually_ge_atTop _)

theorem quiet_mul (hk : Tendsto k atTop atTop) {R : Type} [NormedField R]
    {x y : ℕ → R} (hx : Quiet atTop k x) (hy : Quiet atTop k y) :
    Quiet atTop k (fun j => x j * y j) := by
  intro ε he
  filter_upwards [hx _ (half_pos he),hy _ (half_pos he),hk.eventually (eventually_gt_atTop 0)]
    with j ha hb hc
  rw [norm_mul,← add_halves ε,Real.rpow_add hc]
  exact mul_le_mul ha hb (norm_nonneg _) ((norm_nonneg _).trans ha)

private theorem quiet_add (hk : Tendsto k atTop atTop) {x y : ℕ → ℂ}
    (hx : Quiet atTop k x) (hy : Quiet atTop k y) :
    Quiet atTop k (fun j => x j + y j) := by
  intro ε he
  filter_upwards [hx _ (half_pos he),hy _ (half_pos he),hk.eventually (eventually_gt_atTop 0),
    ((tendsto_rpow_atTop (half_pos he)).comp hk).eventually (eventually_ge_atTop 2)] with j a b c d
  rw [← add_halves ε,Real.rpow_add c]
  refine (norm_add_le _ _).trans ((add_le_add a b).trans ?_)
  rw [← two_mul]
  exact mul_le_mul_of_nonneg_right d ((norm_nonneg _).trans a)

private theorem quiet_sum (hk : Tendsto k atTop atTop) {x : ℕ → n → ℂ}
    (h : ∀ i, Quiet atTop k (fun j => x j i)) (s : Finset n) :
    Quiet atTop k (fun j => ∑ i ∈ s, x j i) := by
  classical
  induction s using Finset.induction with
  | empty => simp only [Finset.sum_empty]; exact quiet_const hk 0
  | @insert i s hi ih => simp_rw [Finset.sum_insert hi]; exact quiet_add hk (h i) ih

private theorem quiet_prod (hk : Tendsto k atTop atTop) {x : ℕ → n → ℂ}
    (h : ∀ i, Quiet atTop k (fun j => x j i)) (s : Finset n) :
    Quiet atTop k (fun j => ∏ i ∈ s, x j i) := by
  classical
  induction s using Finset.induction with
  | empty => simp only [Finset.prod_empty]; exact quiet_const hk 1
  | @insert i s hi ih => simp_rw [Finset.prod_insert hi]; exact quiet_mul hk (h i) ih

theorem small_mul [Fintype m] (hk : Tendsto k atTop atTop)
    {U : ℕ → Matrix n m ℂ} {V : ℕ → Matrix m r ℂ}
    (hu : SubpowerNormMatrix atTop k U) (hv : SubpowerNormMatrix atTop k V) :
    SubpowerNormMatrix atTop k (fun j => U j * V j) := by
  intro i a
  simp_rw [mul_apply]
  apply quiet_sum hk
  exact fun b => quiet_mul hk (hu i b) (hv b a)

theorem small_cast {B : ℕ → Matrix (Fin q) n ℤ} (h : SubpowerNormMatrix atTop k B) :
    SubpowerNormMatrix atTop k (fun j => castB (B j)) := by
  intro i a ε he
  simpa only [castB,Matrix.map_apply,Complex.norm_intCast,Int.norm_eq_abs] using h i a ε he

private theorem small_det (hk : Tendsto k atTop atTop) {U : ℕ → Matrix (Fin q) (Fin q) ℂ}
    (hu : SubpowerNormMatrix atTop k U) : Quiet atTop k (fun j => (U j).det) := by
  simp_rw [det_apply']
  apply quiet_sum hk
  intro σ
  apply quiet_mul hk (quiet_const hk _)
  apply quiet_prod hk
  exact fun i => hu (σ i) i

private theorem small_adj (hk : Tendsto k atTop atTop) {U : ℕ → Matrix (Fin q) (Fin q) ℂ}
    (hu : SubpowerNormMatrix atTop k U) :
    SubpowerNormMatrix atTop k (fun j => (U j).adjugate) := by
  intro i a
  simp_rw [adjugate_apply]
  apply small_det hk
  intro x y
  by_cases h : x = a
  · simp_rw [h,updateRow_self]; exact quiet_const hk _
  · simp_rw [updateRow_ne h]; exact hu x y

theorem small_minor [Fintype n] {B : ℕ → Matrix (Fin q) n ℤ}
    (h : SubpowerNormMatrix atTop k B) (c : ∀ j, Chart (B j)) :
    SubpowerNormMatrix atTop k (fun j => (c j).D) := by
  intro i a ε he
  filter_upwards [eventually_all.mpr (fun b => small_cast h i b ε he)] with j hj
  exact hj ((c j).a a)

theorem small_minor_inv [Fintype n] (hk : Tendsto k atTop atTop)
    {B : ℕ → Matrix (Fin q) n ℤ}
    (h : SubpowerNormMatrix atTop k B) (c : ∀ j, Chart (B j)) :
    SubpowerNormMatrix atTop k (fun j => (c j).D⁻¹) := by
  intro i a ε he
  filter_upwards [small_adj hk (small_minor h c) i a ε he] with j hj
  rw [Matrix.inv_def,Ring.inverse_eq_inv,Matrix.smul_apply,smul_eq_mul,norm_mul,norm_inv]
  exact (mul_le_of_le_one_left (norm_nonneg _) (inv_le_one_of_one_le₀ (c j).det_ge)).trans hj

theorem quiet_col [Fintype n] (hk : Tendsto k atTop atTop) {U : ℕ → Matrix n m ℂ} (h : SubpowerNormMatrix atTop k U)
    (a : m) : Quiet atTop k (fun j => ‖(U j).col a‖) := by
  intro ε he
  filter_upwards [eventually_all.mpr (fun i => h i a ε he),hk.eventually (eventually_ge_atTop 0)] with j hj hpos
  rw [Real.norm_eq_abs,abs_of_nonneg (norm_nonneg _)]
  exact (pi_norm_le_iff_of_nonneg (Real.rpow_nonneg hpos _)).mpr hj

end AbsoluteHodge.Bridge.OrbitFrame
