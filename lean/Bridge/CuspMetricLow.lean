module
public import Bridge.CuspMetric
import OAI.NumberTheory.Transcendence.IteratedPeriods.HodgeLengthEstimates
import Mathlib.LinearAlgebra.Dual.Lemmas

/-! Weak lower-envelope criterion for the negative weights. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.Disk.Shore
open Matrix Filter Topology Asymptotics
open OAI.NumberTheory.Transcendence Groups PeriodBounds SchwarzBounds
open IteratedPeriods IteratedPeriods.Monodromy MumfordTate.Spec
open scoped Matrix.Norms.Operator ComplexOrder
set_option maxHeartbeats 1600000
variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    {M : MHS I} {L : MHS J} {T N : Mat J} {f : ℂ → Filtration J}
    {B : Pairing J} {D : Matrix J I ℂ} {r : ℝ}

private theorem realize_dual (B : Pairing J) (g : Module.Dual ℂ (J → ℂ)) :
    ∃ w, ∀ z, g z = B.h w z := by
  let b := Pi.basisFun ℂ J
  let v (i : J) := g (b i)
  obtain ⟨w,hw⟩ := mat_surj B.isUnit (star v)
  refine ⟨w, fun z => ?_⟩
  change g z = star w ⬝ᵥ B.Q *ᵥ z
  have eq : star (B.Q *ᵥ w) ⬝ᵥ z = star w ⬝ᵥ B.Q *ᵥ z := by
    rw [adjoint_dot, B.herm.eq]
  rw [← eq,hw,star_star,dotProduct_comm]
  conv_lhs => rw [← b.sum_repr z, map_sum]
  simp [dotProduct,b,v]

private theorem skew_kernel (h : B.Skew N) (d : ℕ) (w : J → ℂ)
    (zero : ∀ z, B.h w (N^d *ᵥ z) = 0) : N^d *ᵥ w = 0 := by
  induction d generalizing w with
  | zero =>
    simp only [pow_zero, one_mulVec] at zero ⊢
    obtain ⟨z,hz⟩ := mat_surj B.isUnit w
    specialize zero z
    change star w ⬝ᵥ B.Q *ᵥ z = 0 at zero
    rw [hz] at zero
    exact dotProduct_star_self_eq_zero.mp zero
  | succ d ih =>
    rw [pow_succ,←mulVec_mulVec]
    refine ih _ fun z => ?_
    have eq := eq_neg_of_add_eq_zero_left h
    specialize zero z
    rw [pow_succ',←mulVec_mulVec] at zero
    change star w ⬝ᵥ B.Q *ᵥ N *ᵥ N ^ d *ᵥ z = 0 at zero
    change star (N *ᵥ w) ⬝ᵥ B.Q *ᵥ N ^ d *ᵥ z = 0
    rw [adjoint_dot,mulVec_mulVec,eq,neg_mulVec,←mulVec_mulVec,dotProduct_neg,zero,neg_zero]

theorem skew_range_of_annihilates (h : B.Skew N) (d : ℕ) (x : J → ℂ)
    (ann : ∀ w, N^d *ᵥ w = 0 → B.h w x = 0) : ∃ y, N^d *ᵥ y = x := by
  change x ∈ LinearMap.range (N^d).toLin'
  refine (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff _ _).mp fun g hg => ?_
  obtain ⟨w,hw⟩ := realize_dual B g
  rw [hw]
  refine ann w (skew_kernel h d w fun z => ?_)
  rw [←hw]
  exact (Submodule.mem_dualAnnihilator ..).mp hg _ ⟨z,rfl⟩


/-- The exponent is one smaller than the exponent in the usual big-O test.
For a = -1 only arbitrarily small values arbitrarily far out are needed. -/
def WeakMetricWeights (M : MHS I) (B : Pairing J) (f : ℂ → Filtration J)
    (D : Matrix J I ℂ) : Prop :=
  ∀ a : ℤ, a < 0 → ∀ v ∈ M.W a, ∀ ε : ℝ, 0 < ε → ∃ᶠ y : ℝ in atTop,
    y ^ (-a-1) * B.lengthSq (f (Complex.I * y)) (D *ᵥ v) < ε

theorem negative_of_weak_metric (h : IsPolarizedPeriodDisk B 0 T r f)
    (lim : SchwarzBounds.Limit 0 T f L)
    (hW : WeakMetricWeights M B f D) : NegativeLifts M T D := by
  intro a ha v hv
  apply skew_range_of_annihilates h.isSkew_logarithm
  intro w hw
  have weight : w ∈ L.W (-a-1) := by
    rw [lim.weight,sub_zero]
    have := mem_mw (N := logarithm T) (v := w) (j := 0) (k := (-a-1).toNat)
      (a := -a-1) (by omega) (by
        rw [pow_zero,one_mulVec,show (-a-1).toNat+1 = (-a).toNat by omega]; exact hw)
    simpa using this
  obtain ⟨c,hc,bound⟩ := isBigO_iff'.mp (PP.fixed_length h lim weight)
  by_contra ne
  let q := ‖B.h w (D *ᵥ v)‖ ^ 2
  have pos : 0 < q := pow_pos (norm_pos_iff.mpr ne) _
  obtain ⟨y,small,up,yr,yp⟩ := ((hW a ha v hv (q / c) (div_pos pos hc)).and_eventually
    (bound.and ((eventually_gt_atTop r).and (eventually_gt_atTop 0)))).exists
  have e := norm_polarization_sq_le (h.pure (Complex.I * y) (by simpa using yr)).1 w (D *ᵥ v)
  rw [Real.rpow_intCast,Real.norm_of_nonneg (by positivity : 0 ≤ y ^ (-a-1)),
    Real.norm_of_nonneg (show 0 ≤ B.lengthSq _ w from norm_nonneg _)] at up
  apply (not_lt_of_ge (show q ≤ c * (y ^ (-a-1) * B.lengthSq (f (Complex.I * y)) (D *ᵥ v)) from ?_))
  · exact (lt_div_iff₀' hc).mp small
  rw [←mul_assoc]
  exact e.trans (mul_le_mul_of_nonneg_right up (norm_nonneg _))

#print axioms skew_range_of_annihilates
#print axioms negative_of_weak_metric
end AbsoluteHodge.Bridge.Disk.Shore
