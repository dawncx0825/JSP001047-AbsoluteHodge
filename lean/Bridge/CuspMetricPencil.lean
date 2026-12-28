module
public import Bridge.CuspMetricUniform

/-! The two smooth-fibre estimates can be made before the primitive
quotient, on the actual specialization into the full middle group. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.Affine.Pencil
open AlgebraicGeometry CategoryTheory Limits Filter Set Matrix Topology
open OAI.NumberTheory.Transcendence IteratedPeriods
open PeriodBounds PeriodBounds.MarkedSystems PeriodBounds.GeometricFamilies Puiseux
open Groups RankTest.Tate Betti Disk Disk.Shore
attribute [local instance] AnRegular.assembled Poincare.assembled
set_option maxHeartbeats 2200000
variable {W : Hall} {M : AffineCompactification W.A} {a : ℕ}
    {I : Type} [Fintype I] [DecidableEq I] {i : ℤ}
    (b : Marking W I (Cell.single M.U) i) (e : i = (M.d : ℤ))
    (A : PencilModel W M a) (X : HodgeSystem 2 W (I × Unit))
local notation "V₀" => A.Q.R.tensor (HodgeSystem.tate 2 A.Q.C.W a)
local notation "T₀" => A.Q.T
local notation "D₀" => A.Q.H
local notation "X₀" => HodgeSystem.dual (X.pull A.route)
variable (sp : Before (i := i) A)
local notation "Dℂ" => Matrix.map (specialized M b e sp) (algebraMap ℚ ℂ)

theorem pencil_metric_checks
    (fix : ∀ v, ((T₀).mon (V₀).toArithmeticSystem).val *ᵥ sp v = sp v)
    (hW : WeakMetricWeights ((X₀).fiber (D₀).zero) A.Q.pol.polar.choose
      ((T₀).flag (V₀) (D₀).zero) Dℂ)
    (hF : ∀ x, Function.Injective ((D₀).loc x) →
      MetricFlags ((X₀).fiber x) A.Q.pol.polar.choose ((T₀).flag (V₀) x) Dℂ) :
    LimitChecks (X.pull A.route) (T₀) A.B.V (specialized M b e (projectSpecial A sp)) := by
  obtain ⟨C,hc,bound⟩ := uniform_hodge_bound A.Q.pol A.B.pol A.B.out
  let d := A.B.out.β.map (algebraMap ℚ ℂ)
  apply limitChecks_of_weak_metric A.B.pol A.B.nil (special_fixed b e A sp fix)
  · rw [special_product,Matrix.map_mul]
    intro j hj u hu ε he
    refine ((hW j hj u hu (ε / C) (div_pos he hc)).and_eventually
      (eventually_gt_atTop 0)).mono fun y hy => ?_
    have yp := hy.2
    rw [←mulVec_mulVec]
    exact lt_of_le_of_lt
      (mul_le_mul_of_nonneg_left (bound ((T₀).atZ (D₀).zero (Complex.I * y)) _) (by positivity : 0 ≤ y ^ (-j-1)))
      (by rw [mul_left_comm]; exact (lt_div_iff₀' hc).mp hy.1)
  · rw [special_product,Matrix.map_mul]
    intro x hx j u hu k
    filter_upwards [hF x hx j u hu (k-1),eventually_ge_atTop C] with y hy yc
    obtain ⟨v,hv,he⟩ := hy
    let t := (T₀).atZ x (Complex.I * y)
    refine ⟨d *ᵥ v,(((A.B.out.morph t).strictF j).le.trans inf_le_right) ⟨v,hv,rfl⟩,?_⟩
    have yp := hc.trans_le yc
    rw [←mulVec_mulVec,←mulVec_sub]
    apply (bound t _).trans
    apply (mul_le_mul yc he (norm_nonneg _) yp.le).trans
    have e' : y * y ^ (k-1) = y ^ k := by
      calc
        _ = y ^ ((1:ℤ) + (k-1)) := by rw [zpow_add₀ yp.ne',zpow_one]
        _ = _ := by rw [show (1:ℤ) + (k-1) = k by omega]
    rw [mul_left_comm,e']

#print axioms pencil_metric_checks
end AbsoluteHodge.Bridge.Affine.Pencil
