module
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

set_option maxHeartbeats 700000 in
theorem field_estimate : FieldEstimate := by
  intro digit α B interp fold spry t P hP K N W T b d
  obtain ⟨C,hC,est⟩ := Variations.uniform d
  obtain ⟨c,hc,rates⟩ := grid_rates b
  obtain ⟨h,hlim,energy⟩ := grid_energy b
  let D := c + C*d^2
  refine ⟨D,fun k => C*h k,by unfold D; positivity,?_,?_⟩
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

end AbsoluteHodge.Bridge.K1
