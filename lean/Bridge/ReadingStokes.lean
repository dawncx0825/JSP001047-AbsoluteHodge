module
public import Bridge.ReadingProduct

@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.Disk.Shore.Weights
open OAI.NumberTheory.Transcendence Analytic Form
open CategoryTheory Opposite Finset
set_option maxHeartbeats 1600000
variable {X : Type} [TopologicalSpace X] [Plots X] {ι : Type} [LinearOrder ι]
    (g : ι → Form X) (hg : ∀ i, (g i).HasDeg 0)

variable [Fintype ι]

theorem reindex {E : Type} [AddCommMonoid E] (f : Finset ι → ι → E) :
    (∑ a : Finset ι, ∑ i ∈ univ \ a, f a i) =
      ∑ a : Finset ι, ∑ i ∈ a, f (a.erase i) i := by
  have left (a : Finset ι) : univ \ a = univ.filter (fun i => i ∉ a) := by ext; simp
  have right (a : Finset ι) : (∑ i ∈ a, f (a.erase i) i) =
      ∑ i ∈ univ.filter (fun i => i ∈ a), f (a.erase i) i := by simp
  simp_rw [right,left,sum_filter]
  conv_lhs => rw [sum_comm]
  conv_rhs => rw [sum_comm]
  apply sum_congr rfl
  intro i _
  rw [← sum_filter,← sum_filter]
  apply sum_bij' (fun a _ => insert i a) (fun a _ => a.erase i)
  · intro a ha; exact erase_insert (mem_filter.mp ha).2
  · intro a ha; exact insert_erase (mem_filter.mp ha).2
  · intro a ha; rw [erase_insert (mem_filter.mp ha).2]
  · intro a ha; simp
  · intro a ha; simp

def mix (γ : Cube ι → Form X) :=
  ∑ a : Finset ι, coeff g univ a * γ (op a)

def faces (γ : Cube ι → Form X) (a : Finset ι) :=
  ∑ i ∈ a, Cube.sign (op a) i • γ (op (a.erase i))

include hg in
theorem diff_mix (γ : Cube ι → Form X) :
    d (mix g γ) = ∑ a : Finset ι,
      coeff g univ a * (faces γ a + Cx.sign a.card • d (γ (op a))) := by
  unfold mix
  simp only [map_sum,d_mul,coeff_d g hg _ _ (subset_univ _),
    coeff_sign g hg _ _ (subset_univ _),mul_add,sum_add_distrib,sum_mul]
  congr 1
  · rw [reindex]
    apply sum_congr rfl
    intro a _
    rw [faces,mul_sum]
    apply sum_congr rfl
    intro i hi
    have s : Cube.sign (op (a.erase i)) i = Cube.sign (op a) i := by
      simpa [Cube.erase] using Cube.sign_erase (a := op a) (j := i) hi i
    rw [insert_erase hi,s,smul_mul_assoc,mul_smul_comm]
  · apply sum_congr rfl
    intro a _
    rw [smul_mul_assoc,mul_smul_comm]

#print axioms diff_mix
end AbsoluteHodge.Bridge.Disk.Shore.Weights
