module
public import Bridge.CuspMetricTerm
import Mathlib.Tactic.Ring

/-! Pointwise estimate for the full sum, with only the minimum
number of differentials retained in the decay rate. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.Disk.Shore
open OAI.NumberTheory.Transcendence Analytic Form Kahler Module
open scoped ComplexOrder
set_option maxHeartbeats 3300000
variable {I J : Type*} {X Y : Type}
    [TopologicalSpace X] [Plots X] [CManifold X] [CompactSpace X]
    [TopologicalSpace Y] [Plots Y] [CManifold Y] [CompactSpace Y] [TopologicalSpace.MetrizableSpace Y]
    {τ : KForm X} {S : KForm Y} (P : I → LogPole X)
    (s : Finset J) (l : J → List I) (γ : J → Form X) (r : J → ℕ) (n k : ℕ)
    {R ε M : ℝ} {C : J → ℝ} (L : LogProfile R ε)
    (f : Y → X) (hf : HolImmersion f)
local notation "p₀" => pullGlobal f (fun y => RegAt.smoothAt (hf.holAt y))

def cutoffSum (g : I → Form X) (s : Finset J) (l : J → List I) (γ h : J → Form X) :=
  ∑ j ∈ s, h j * (chainForm g (l j) * γ j)

theorem cutoffSum_degree (da : ∀ j ∈ s, (γ j).HasDeg (r j))
    (degree : ∀ j ∈ s, (l j).length + r j = n)
    {h : J → Form X} (dh : ∀ j ∈ s, (h j).HasDeg 0) :
    (cutoffSum (fun i => (P i).g L) s l γ h).HasDeg n := by
  refine hasDeg_sum fun j hj => ?_
  rw [← degree j hj,Nat.cast_add]
  have t := chain_degree (fun i => (P i).g_degree L) (l j)
  simpa only [zero_add] using (dh j hj).mul (t.mul (da j hj))

def sumConstant (s : Finset J) (l : J → List I) (r : J → ℕ) (n : ℕ) (M : ℝ) (C : J → ℝ) :=
  (2:ℝ)^s.card * ∑ j ∈ s, termConstant n (r j) (l j).length M (C j)

theorem cutoffSum_bound (hd : PureDim Y n) (he : 0 ≤ ε) (hle : ε ≤ 1) (hM : 0 ≤ M)
    (hs : Stronger S (τ.pull f hf)) (hc : SlopeControl S (fun i => ((P i).pull f hf.holAt).g L) (ε*M))
    (deep : ∀ j ∈ s, k ≤ (l j).length) (da : ∀ j ∈ s, (γ j).HasDeg (r j))
    (cp : ∀ j, 0 ≤ C j) (hγ : ∀ j x, BoundedAt τ (γ j) (C j) x)
    {h : J → Form X} (dh : ∀ j ∈ s, (h j).HasDeg 0) (ch : ∀ j ∈ s, ∀ x, ‖(h j).value x‖ ≤ 1) :
    Dominated S ((p₀) (cutoffSum (fun i => (P i).g L) s l γ h))
      ((sumConstant s l r n M C:ℂ) * (ε:ℂ)^k) 0 := by
  intro a e m b hb y hy
  have eq := pure_n hd e hy
  subst a
  rw [map_zero,add_zero,eval_sub,eval_smul,map_sub,map_smul,smul_eq_mul,sub_nonneg,
    energyDensity,energyDensity,S.eval_density e hy,S.eval_density e hy,
    eval_one (tests_chart e hy),cutoffSum,map_sum,eval_sum,mul_assoc]
  let A := fun j => termConstant n (r j) (l j).length M (C j)
  have ha (j) : 0 ≤ A j := by
    have := cp j
    unfold A termConstant
    positivity
  unfold sumConstant
  rw [Complex.ofReal_mul,Complex.ofReal_pow,Complex.ofReal_ofNat,Complex.ofReal_sum]
  exact density_total (S.positive e hy) hb s _ A
    (mul_nonneg (pow_nonneg (by exact_mod_cast he) _)
      (density_nonneg (S.positive e hy) hb _)) (fun j _ => ha j)
      (fun j hj => chain_term P f hf L e b hb hy he hle hM hs hc (l j)
        (deep j hj) (da j hj) (cp j) (hγ j) (dh j hj) (ch j hj))

#print axioms cutoffSum_degree
#print axioms cutoffSum_bound
end AbsoluteHodge.Bridge.Disk.Shore
