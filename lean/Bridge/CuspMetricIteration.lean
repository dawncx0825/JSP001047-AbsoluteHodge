module
public import Bridge.CuspMetricChain
public import Bridge.CuspMetricPull
import Mathlib.Tactic.Ring

/-! Uniform k-th power decay of the iterated cutoff in the moving
Kähler metric. The metric is cohomologous to the original pullback,
so Lefschetz forms and the polarized norm are unchanged. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.Disk.Shore
open OAI.NumberTheory.Transcendence Analytic Form Kahler Module Betti
open TopologicalSpace (MetrizableSpace)
open scoped ComplexOrder
set_option maxHeartbeats 3600000
variable {I J : Type*} [Fintype I] {X : Type}
    [TopologicalSpace X] [Plots X] [CManifold X] [CompactSpace X]

theorem uniform_chain_estimate [DrCmp] (τ : KForm X) (P : I → LogPole X)
    (s : Finset J) (l : J → List I) (γ : J → Form X) (r : J → ℕ) (n k : ℕ)
    (da : ∀ j ∈ s, (γ j).HasDeg (r j))
    (degree : ∀ j ∈ s, (l j).length + r j = n)
    (deep : ∀ j ∈ s, k ≤ (l j).length) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ {R ε : ℝ}, ∀ L : LogProfile R ε, 0 ≤ ε → ε ≤ 1 →
      ∀ h : J → Form X, (∀ j ∈ s, (h j).HasDeg 0) → (∀ j ∈ s, ∀ x, ‖(h j).value x‖ ≤ 1) →
      ∀ {Y : Type} [TopologicalSpace Y] [Plots Y] [CManifold Y] [CompactSpace Y]
        [MetrizableSpace Y] (f : Y → X) (hf : HolImmersion f), PureDim Y n →
      ∃ S : KForm Y, S.betti = (τ.pull f hf).betti ∧
        hodgeEnergy S n (pullGlobal f (fun y => (hf.holAt y).smoothAt)
          (∑ j ∈ s, h j * (chainForm (fun i => (P i).g L) (l j) * γ j))) ≤
            (finrank ℂ (S.harm 0) : ℂ) * ((K:ℂ) * (ε:ℂ)^k) := by
  obtain ⟨M,hM,hs⟩ := metric_uniform τ P n
  choose C cp hγ using fun j => boundedAt_uniform (halfK τ) (γ j)
  have hT : 0 ≤ sumConstant s l r n M C := by
    refine mul_nonneg (by positivity) (Finset.sum_nonneg fun j _ => ?_)
    have := cp j
    unfold termConstant
    positivity
  refine ⟨(n.factorial:ℝ)⁻¹ * sumConstant s l r n M C,by positivity,?_⟩
  intro R ε L he hle h dh ch Y _ _ _ _ _ f hf hd
  obtain ⟨S,eq,str,slope⟩ := hs L he f hf hd
  let α := pullGlobal f (fun y => (hf.holAt y).smoothAt)
    (cutoffSum (fun i => (P i).g L) s l γ h)
  have hb : Dominated S α ((sumConstant s l r n M C:ℂ) * (ε:ℂ)^k) 0 :=
    cutoffSum_bound P s l γ r n k L f hf hd he hle hM.le str slope
      deep da (fun j => (cp j).le) hγ dh ch
  have d' : α.HasDeg n := (cutoffSum_degree P s l γ r n L da degree dh).pull
    (f := f) (fun y _ => (hf.holAt y).smoothAt) (fun _ _ => trivial)
  refine ⟨S,eq,(energy_bound S n d' hb).trans_eq ?_⟩
  push_cast
  ring

#print axioms uniform_chain_estimate
end AbsoluteHodge.Bridge.Disk.Shore
