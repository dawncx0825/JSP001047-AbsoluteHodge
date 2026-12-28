module
public import OAI.NumberTheory.Transcendence.PeriodBounds.OrbitSpeed.GridFields
public import OAI.NumberTheory.Transcendence.PeriodBounds.Vec.SpeedProofs

/-! Restriction of a square to a weight line. Extract uniform rate and
energy bounds without requiring that the testing filter equal the scale filter. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.K1
open OAI.NumberTheory.Transcendence PeriodBounds Schanuel.MovingFlags LimitStates
open Filter Topology Vec

theorem grid_inputs : GridInputs := by
  intro _ _ α B t P K N W speed c
  have picked (i j : ℤ × ℤ) (hi : Grid.In N i) (hj : Grid.In N j) :
      ∀ b, Grid.In N (pick i j b) := by
    intro b
    cases b
    · exact hi
    · exact hj
  have pick_eq (i j : ℤ × ℤ) (x : α) :
      (StateSpace.cfamily fun b => W.raw (pick i j b) x) = pair (W.raw i x) (W.raw j x) := by
    unfold pair
    congr 1
    funext b
    cases b <;> rfl
  constructor
  · refine ⟨K.grows.eventually (eventually_ge_atTop _),fun _ h => (c.good h).maxwell,
      fun i j hi hj => ⟨speed (Nat.card Bool),?_⟩,fun _ _ h => c.energy h⟩
    filter_upwards [c.rate (pick i j) (picked i j hi hj)] with x hx
    rw [← pick_eq]
    exact hx
  · intro b all big
    refine ⟨Eventually.of_forall big,fun i h => Eventually.of_forall (fun x => all.maxwell i x h),
      fun i j hi hj => ⟨speed (Nat.card Bool),Eventually.of_forall fun x => ?_⟩,fun _ _ h => c.energy h⟩
    rw [← pick_eq]
    exact all.rate _ x (picked i j hi hj)

variable [Digit] {α : Type} {B : Batch α} {t : Therm} {P : PairGauge}
  {K : LogScale B.U} {N : ℕ} {W : Square B t} {T : Filter α}

private def square (N : ℕ) : Finset (ℤ × ℤ) :=
  (Finset.Icc (-(N:ℤ)) (N:ℤ)) ×ˢ (Finset.Icc (-(N:ℤ)) (N:ℤ))

omit [Digit] in
private lemma mem_square {i : ℤ × ℤ} : i ∈ square N ↔ Grid.In N i := by
  simp only [square,Finset.mem_product,Finset.mem_Icc,Grid.In]

theorem grid_rates [∀ i, (B.arena i).FlagInterpolation] [∀ i, (B.arena i).Fold]
    (b : LineBudget P K N W T) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ k in T, 1 ≤ K.height k ∧
      (∀ i, Grid.In N i → (W.raw i k).Maxwell) ∧
      ∀ i j, Grid.In N i → Grid.In N j →
        OrbitBound (pair (W.raw i k) (W.raw j k)) (Real.exp (c * K.height k)) := by
  classical
  let I := square N
  have rate (x : ↥(I ×ˢ I)) := b.rate _ _ (mem_square.mp (Finset.mem_product.mp x.2).1)
    (mem_square.mp (Finset.mem_product.mp x.2).2)
  choose f hf using rate
  let c := 1 + ∑ x, |f x|
  refine ⟨c,by unfold c; positivity,?_⟩
  filter_upwards [b.height,(eventually_all_finset I).mpr (fun i h => b.node i (mem_square.mp h)),
    eventually_all.mpr hf] with k hk hm hr
  refine ⟨hk,fun _ h => hm _ (mem_square.mpr h),fun i j hi hj => ?_⟩
  let x : ↥(I ×ˢ I) := ⟨(i,j), Finset.mem_product.mpr ⟨mem_square.mpr hi,mem_square.mpr hj⟩⟩
  have le : f x ≤ c := (le_abs_self _).trans ((Finset.single_le_sum
    (f := fun x => |f x|) (fun _ _ => abs_nonneg _) (Finset.mem_univ x)).trans
    (le_add_of_nonneg_left zero_le_one))
  exact MoreSpeed.holds.atA.orbitMono (hr x) (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_right le (zero_le_one.trans hk)))

theorem grid_energy (b : LineBudget P K N W T) :
    ∃ h : α → ℝ, Tendsto (fun k => h k / (Real.log (K.height k) / K.height k)) B.U (𝓝 0) ∧
      ∀ k, 0 ≤ h k ∧ ∀ i j, Grid.Diag N i j → P.H (W.raw i k) (W.raw j k) ≤ h k := by
  classical
  let J := ((square N) ×ˢ (square N)).filter fun x => Grid.Diag N x.1 x.2
  let f (x : (ℤ × ℤ) × (ℤ × ℤ)) (k : α) := P.H (W.raw x.1 k) (W.raw x.2 k)
  refine ⟨fun k => ∑ x ∈ J, |f x k|,?_,fun k => ⟨by positivity,fun i j hij => ?_⟩⟩
  · have one (x) (hx : x ∈ J) :
        Tendsto (fun k => |f x k| / (Real.log (K.height k) / K.height k)) B.U (𝓝 0) := by
      have h := (b.low x.1 x.2 (Finset.mem_filter.mp hx).2).abs
      rw [abs_zero] at h
      apply h.congr'
      filter_upwards [K.grows.eventually (eventually_gt_atTop 1)] with k hk
      rw [abs_mul,abs_of_pos (div_pos (zero_lt_one.trans hk) (Real.log_pos hk)), div_div_eq_mul_div]
      unfold f
      ring
    simpa only [Finset.sum_const_zero,Finset.sum_div] using tendsto_finsetSum J one
  · have hx : (i,j) ∈ J := Finset.mem_filter.mpr
      ⟨Finset.mem_product.mpr ⟨mem_square.mpr hij.1,mem_square.mpr hij.2.1⟩,hij⟩
    exact (le_abs_self _).trans (Finset.single_le_sum (f := fun x => |f x k|)
      (fun _ _ => abs_nonneg _) hx)

end AbsoluteHodge.Bridge.K1
