module
public import Bridge.ReadingTruncation

@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.Disk.Shore.Weights
open OAI.NumberTheory.Transcendence Analytic Form
open CategoryTheory Opposite Finset
set_option maxHeartbeats 1600000
variable {X : Type} [TopologicalSpace X] [Plots X] {ι : Type} [LinearOrder ι]
    (g : ι → Form X) (hg : ∀ i, (g i).HasDeg 0)

variable {n : ℤ} {γ : Cube ι → Form X} (dg : ∀ a, (γ a).HasDeg (n - (a.unop.card:ℤ) - 1))
include dg in
theorem faces_deg (a : Finset ι) : (faces γ a).HasDeg (n - (a.card:ℤ)) := by
  apply hasDeg_sum
  intro i hi
  have e : n - (((a.erase i).card):ℤ) - 1 = n - (a.card:ℤ) := by
    have := card_erase_add_one hi
    omega
  have h := dg (op (a.erase i))
  rw [unop_op,e] at h
  rw [← Int.cast_smul_eq_zsmul ℂ]
  exact h.smul _

include hg in
theorem coeff_degree (s a : Finset ι) (ha : a ⊆ s) :
    (coeff g s a).HasDeg (a.card:ℤ) := by
  induction s using Finset.induction_on_min generalizing a with
  | empty =>
    obtain rfl := Finset.subset_empty.mp ha
    simpa [coeff] using (hasDeg_one (X := X) (U := ⊤))
  | insert i s l ih =>
    have hn : i ∉ s := fun hi => lt_irrefl _ (l i hi)
    rw [cons_coeff g l]
    by_cases hi : i ∈ a
    · have le : a.erase i ⊆ s := fun j hj =>
        (mem_insert.mp (ha (mem_of_mem_erase hj))).resolve_left (mem_erase.mp hj).1
      have E : coeff g s a = coeff g s (a.erase i) := by
        simpa only [insert_erase hi] using ignore g hn (a.erase i)
      have hc : (a.card:ℤ) = (0+1)+((a.erase i).card:ℤ) := by have := card_erase_add_one hi; omega
      rw [ite_eq_left hi,E,hc]
      exact (hg i).d.mul (ih _ le)
    · have le : a ⊆ s := fun j hj => (mem_insert.mp (ha hj)).resolve_left (by rintro rfl;contradiction)
      rw [ite_eq_right hi]
      simpa only [zero_add] using (hg i).mul (ih _ le)

variable [Fintype ι]
include hg dg
theorem layer_deg (k : ℕ) : (layer g k γ).HasDeg n := by
  apply hasDeg_sum
  intro a _
  simpa only [add_sub_cancel] using (coeff_degree g hg _ _ (subset_univ a)).mul (faces_deg dg a)

theorem mix_deg (k : ℕ) : (mix g (trunc k γ)).HasDeg (n-1) := by
  apply hasDeg_sum
  intro a _
  by_cases h : a.card < k
  · simp only [trunc,ite_eq_left h]
    have e := (coeff_degree g hg _ _ (subset_univ a)).mul (dg (op a))
    rwa [unop_op,show (a.card:ℤ) + (n - a.card - 1) = n-1 by omega] at e
  · simp only [trunc,ite_eq_right h,mul_zero]
    exact hasDeg_zero _

#print axioms faces_deg
#print axioms layer_deg
#print axioms mix_deg
end AbsoluteHodge.Bridge.Disk.Shore.Weights
