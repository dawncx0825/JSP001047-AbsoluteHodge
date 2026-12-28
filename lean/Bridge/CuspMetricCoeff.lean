module
public import Bridge.CuspMetricWedge
public import Bridge.ReadingWedge

/-! Put the undifferentiated factors of a sorted product in front,
without changing the order of the differentials. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.Disk.Shore.Weights
open OAI.NumberTheory.Transcendence Analytic Form
open Finset
set_option maxHeartbeats 2400000
variable {X : Type} [TopologicalSpace X] [Plots X] {ι : Type} [LinearOrder ι]
    (g : ι → Form X) (hg : ∀ i, (g i).HasDeg 0) (bg : ∀ i x, ‖(g i).value x‖ ≤ 1)

include hg bg in
theorem coeff_split (s a : Finset ι) (ha : a ⊆ s) :
    ∃ h : Form X, h.HasDeg 0 ∧ (∀ x, ‖h.value x‖ ≤ 1) ∧
      coeff g s a = h * chainForm g (a.sort (· ≤ ·)) := by
  induction s using Finset.induction_on_min generalizing a with
  | empty =>
    obtain rfl := Finset.subset_empty.mp ha
    refine ⟨1,hasDeg_one,?_,by simp [coeff,chainForm]⟩
    intro x
    rw [value_one (show x ∈ (⊤ : TopologicalSpace.Opens X) from trivial),norm_one]
  | insert i s l ih =>
    have hn : i ∉ s := fun hi => lt_irrefl _ (l i hi)
    rw [cons_coeff g l]
    by_cases hi : i ∈ a
    · have le : a.erase i ⊆ s := fun _ hj =>
        (mem_insert.mp (ha (mem_of_mem_erase hj))).resolve_left (mem_erase.mp hj).1
      have E : coeff g s a = coeff g s (a.erase i) := by
        simpa only [insert_erase hi] using ignore g hn (a.erase i)
      have t : a.sort (· ≤ ·) = i :: (a.erase i).sort (· ≤ ·) := by
        simpa only [insert_erase hi] using Finset.sort_insert (· ≤ ·)
          (fun j hj => (l j (le hj)).le) (notMem_erase i a)
      obtain ⟨h,dh,bh,eh⟩ := ih _ le
      refine ⟨h,dh,bh,?_⟩
      rw [if_pos hi,E,eh,t,chainForm,chainForm,List.map_cons,List.prod_cons,
        ← mul_assoc,← dh.comm_zero,mul_assoc]
    · have le : a ⊆ s := fun j hj => (mem_insert.mp (ha hj)).resolve_left (by rintro rfl;contradiction)
      obtain ⟨h,dh,bh,eh⟩ := ih _ le
      refine ⟨g i * h,(hg i).mul dh,?_,?_⟩
      · intro x
        rw [value_mul,norm_mul]
        exact mul_le_one₀ (bg i x) (norm_nonneg _) (bh x)
      rw [if_neg hi,eh,mul_assoc]

variable [Fintype ι] [CManifold X] (P : ι → LogPole X) {R ε : ℝ} (L : LogProfile R ε)

theorem coeff_log :
    ∃ h : Finset ι → Form X, (∀ a, (h a).HasDeg 0) ∧
      (∀ a x, ‖(h a).value x‖ ≤ 1) ∧
      ∀ a, coeff (fun i => (P i).g L) univ a = h a * chainForm (fun i => (P i).g L) (a.sort (· ≤ ·)) := by
  have h (i : ι) (x) : ‖((P i).g L).value x‖ ≤ 1 := by
    have r := L.range (Real.log (L.h ((P i).r x)))
    rw [LogPole.g_value,Complex.norm_real,Real.norm_of_nonneg r.1]
    exact r.2
  choose w dw bw ew using fun a =>
    coeff_split (fun i => (P i).g L) (fun i => (P i).g_degree L) h univ a (subset_univ _)
  exact ⟨w,dw,bw,ew⟩

#print axioms coeff_log
end AbsoluteHodge.Bridge.Disk.Shore.Weights
