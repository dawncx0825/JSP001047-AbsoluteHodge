module
public import Bridge.CuspPowerDetector
public import Bridge.CuspLocalPatch

/-! Uniformity on a shrinking neighborhood, tested against arbitrary
smooth plots. Choosing a larger exponent and a smaller radius permits
finite sums and products with any fixed smooth form. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.Disk.Shore.SNC
open OAI.NumberTheory.Transcendence Analytic Form
open Set Filter Topology
set_option maxHeartbeats 2400000
variable {X : Type} [TopologicalSpace X] [Plots X] [CManifold X]
    {P : LogPole X} {a b : ℝ → Form X}

def Small (P : LogPole X) (a : ℝ → Form X) : Prop :=
  ∀ ⦃n : ℕ⦄ (p : Cn n → X) (x), SmoothAt p x → P.r (p x) = 0 →
    ∃ (N : ℕ) (δ C : ℝ), 0 < δ ∧ 0 ≤ C ∧
      ∀ᶠ y in 𝓝 x, ∀ u : ℝ, 0 < u → u ≤ δ →
        P.r (p y) ≤ u^N → ‖(a u).eval p y‖ ≤ u*C

theorem small_zero_germ (h : ∀ x, P.r x = 0 → ∀ᶠ y in 𝓝 x, ∀ u, (a u).ZeroAt y) :
    Small P a := by
  intro n p x hp hz
  refine ⟨1,1,0,one_pos,le_rfl,?_⟩
  filter_upwards [hp.eventually,hp.continuousAt.eventually (h _ hz)] with y hy hv
  intro u _ _ _
  rw [show (a u).eval p y = 0 from (hv u rfl hy).trans (eval_zero ..),norm_zero,mul_zero]

theorem Small.add (ha : Small P a) (hb : Small P b) :
    Small P (fun u => a u + b u) := by
  intro n p x hp hz
  obtain ⟨N,d,C,pd,pC,H⟩ := ha p x hp hz
  obtain ⟨M,e,D,pe,pD,K⟩ := hb p x hp hz
  refine ⟨max N M,min 1 (min d e),C+D,by positivity,add_nonneg pC pD,?_⟩
  filter_upwards [H,K] with y h k
  intro u pu q s
  have ⟨qu,qd,qe⟩ : u ≤ 1 ∧ u ≤ d ∧ u ≤ e := by simpa only [le_min_iff] using q
  rw [eval_add,mul_add]
  exact (norm_add_le _ _).trans (add_le_add
    (h u pu qd (s.trans (pow_le_pow_of_le_one pu.le qu (le_max_left _ _))))
    (k u pu qe (s.trans (pow_le_pow_of_le_one pu.le qu (le_max_right _ _)))))

theorem small_sum {I : Type} (s : Finset I) (α : I → ℝ → Form X)
    (h : ∀ i, Small P (α i)) : Small P (fun u => ∑ i ∈ s, α i u) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa only [Finset.sum_empty] using (small_zero_germ (P := P) (a := fun _ => 0)
      (fun _ _ => Eventually.of_forall fun _ _ => EqAt.refl _ _))
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact Small.add (h i) ih

theorem Small.mul_left (ha : Small P a) (c : Form X) :
    Small P (fun u => c * a u) := by
  intro n p x hp hz
  obtain ⟨N,d,C,pd,pC,H⟩ := ha p x hp hz
  let D := ‖c.eval p x‖ + 1
  have hD : ∀ᶠ y in 𝓝 x, ‖c.eval p y‖ < D :=
    (c.contDiffAt_eval (Analytic.Tests.top hp)).continuousAt.norm.eventually
      (gt_mem_nhds (lt_add_one _))
  refine ⟨N,d,D*C,pd,by unfold D;positivity,?_⟩
  filter_upwards [H,hD] with y h he
  intro u pu q s
  rw [eval_mul,mul_left_comm u]
  exact (norm_mul_le _ _).trans (mul_le_mul he.le (h u pu q s) (norm_nonneg _)
    (by unfold D;positivity))

#print axioms small_sum
#print axioms Small.mul_left
end AbsoluteHodge.Bridge.Disk.Shore.SNC
