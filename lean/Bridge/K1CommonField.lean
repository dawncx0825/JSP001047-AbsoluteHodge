module
public import Bridge.K1PricedBetti
public import Bridge.K1Lines
import OAI.NumberTheory.Transcendence.PeriodBounds.SweepEstimates.ColumnEnergiesProofs

/-! Uniform field bounds on all weight lines. Bound the full frame
by pairwise velocities and absorb the dimension factor into the exponent. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.K1
open OAI.NumberTheory.Transcendence PeriodBounds Schanuel.MovingFlags LimitStates
open Filter Topology Vec
open scoped UpperHalfPlane

private lemma absorb_dimension {c C k : ℝ} {d : ℕ} (hc : 0 < C) (hk : 1 ≤ k) :
    (d:ℝ)^2 * Real.exp (c*k) ≤ Real.exp ((c + C*d^2)*k) / C := by
  rw [le_div_iff₀ hc,add_mul,Real.exp_add]
  calc
    _ = Real.exp (c*k) * (C*d^2) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      ((le_mul_of_one_le_right (by positivity : 0 ≤ C*(d:ℝ)^2) hk).trans
        ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _))) (Real.exp_pos _).le

attribute [local instance] Speed.holds MoreSpeed.holds Variations.holds


variable [Digit] {α : Type} {B : Batch α} {t : Therm} {P : PairGauge}
  {K : LogScale B.U} {N : ℕ} {W : Square B t} {T : Filter α}

private def square (N : ℕ) : Finset (ℤ × ℤ) :=
  (Finset.Icc (-(N:ℤ)) (N:ℤ)) ×ˢ (Finset.Icc (-(N:ℤ)) (N:ℤ))

omit [Digit] in
private lemma mem_square {i : ℤ × ℤ} : i ∈ square N ↔ Grid.In N i := by
  simp only [square,Finset.mem_product,Finset.mem_Icc,Grid.In]

theorem common_field [Arena.Facts] (d : ℕ) (speed : ℕ → ℝ) :
    ∃ D : ℝ, 0 < D ∧ ∀ {α : Type} {B : Batch α}
      [∀ i, (B.arena i).FlagInterpolation] [∀ i, (B.arena i).Fold]
      [∀ i, (B.arena i).Spry] {t : Therm} {P : PairGauge}, Matches P →
      ∀ {K : LogScale B.U} {N : ℕ} {W : Square B t},
        Grid.Core P K N speed W →
        ∃ e : α → ℝ, Tendsto (fun k => e k / (Real.log (K.height k) / K.height k)) B.U (𝓝 0) ∧
          ∀ᶠ k in B.U, FieldBudget N W d k (Real.exp (D * K.height k)) (e k) := by
  classical
  obtain ⟨C,hC,est⟩ := Variations.uniform d
  let c := |speed (Nat.card Bool)| + 1
  let D := c + C*d^2
  refine ⟨D,by unfold D c; positivity,?_⟩
  intro α B interp fold spry t P hP K N W core
  have b := (grid_inputs core).1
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
  have pair_bound (i j) (hi : Grid.In N i) (hj : Grid.In N j) :
      ∀ᶠ k in B.U, OrbitBound (pair (W.raw i k) (W.raw j k)) (Real.exp (c*K.height k)) := by
    filter_upwards [core.rate (pick i j) (picked i j hi hj),b.height] with k hk big
    rw [← pick_eq]
    apply MoreSpeed.atA.orbitMono hk
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right
      ((le_abs_self _).trans (le_add_of_nonneg_right zero_le_one)) (zero_le_one.trans big))
  have rates : ∀ᶠ k in B.U, 1 ≤ K.height k ∧
      (∀ i, Grid.In N i → (W.raw i k).Maxwell) ∧
      ∀ i j, Grid.In N i → Grid.In N j →
        OrbitBound (pair (W.raw i k) (W.raw j k)) (Real.exp (c*K.height k)) := by
    let I := square N
    filter_upwards [b.height,(eventually_all_finset I).mpr (fun i h => b.node i (mem_square.mp h)),
      (eventually_all_finset I).mpr fun i hi => (eventually_all_finset I).mpr fun j hj =>
        pair_bound i j (mem_square.mp hi) (mem_square.mp hj)] with k hk hm hr
    exact ⟨hk,fun _ h => hm _ (mem_square.mpr h),fun i j hi hj =>
      hr i (mem_square.mpr hi) j (mem_square.mpr hj)⟩
  obtain ⟨h,hlim,energy⟩ := grid_energy b
  refine ⟨fun k => C*h k,?_,?_⟩
  · simpa only [mul_zero,mul_div_assoc] using hlim.const_mul C
  filter_upwards [rates] with k hk
  intro n de fn hn S top chart surface meas borel p g hp hg ρ Q F hF w finite
  let H := line W k w
  let v := Real.exp (D * K.height k) / C
  have rated : Rated P H Q F v (h k) := by
    refine ⟨by unfold v; positivity,(energy k).1,fun z i hi => hk.2.1 _ (finite z i hi),?_,?_⟩
    · intro z i hi hi'
      exact (energy k).2 (i,w-i) (i+1,w-(i+1)) ⟨finite z i hi,finite z _ hi',
        Prod.ext rfl (show w-(i+1) = w-i+(-1) by omega)⟩
    · intro z q A hf
      have in_grid (j) := finite z (q j) ((Variations.occurs hf (q j)).mpr ⟨j,rfl⟩)
      have pairs (i j) : OrbitBound (pair (H (q i)) (H (q j))) (Real.exp (c*K.height k)) :=
        hk.2.2 _ _ (in_grid i) (in_grid j)
      have full := Speed.atA.family_of (H ∘ q) (Real.exp_pos _).le
        (fun i => hk.2.1 _ (in_grid i))
        (fun i => Speed.atA.pair_dial (pairs i i))
        (fun i j _ => MoreSpeed.atA.pair_shear (pairs i j))
      apply MoreSpeed.atA.orbitMono full
      exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _)
        (Nat.cast_le.mpr hn) 2) (Real.exp_pos _).le).trans (absorb_dimension hC hk.1)
  have bill := est hP hn hp hg hF rated
  rw [show C*v = Real.exp (D*K.height k) from mul_div_cancel₀ _ hC.ne'] at bill
  exact ⟨bill,fun z q A hf => Variations.assignment.choice (hF.positive _ z.2) (rated.node z) hf⟩

#print axioms common_field
end AbsoluteHodge.Bridge.K1
