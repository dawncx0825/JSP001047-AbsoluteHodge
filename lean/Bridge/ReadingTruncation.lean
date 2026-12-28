module
public import Bridge.ReadingStokes
public import Bridge.OpenNeighborhood

@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.Disk.Shore.Weights
open OAI.NumberTheory.Transcendence Analytic Form
open CategoryTheory Opposite Finset
set_option maxHeartbeats 1600000
variable {X : Type} [TopologicalSpace X] [Plots X] {ι : Type} [LinearOrder ι]
    (g : ι → Form X) (hg : ∀ i, (g i).HasDeg 0)

open Compact.Axis
variable [Fintype ι]

def trunc (k : ℕ) (γ : Cube ι → Form X) (a : Cube ι) : Form X :=
  if a.unop.card < k then γ a else 0

theorem faces_congr (a : Finset ι) (k : ℕ) (γ : Cube ι → Form X) :
    faces (trunc k γ) a = if a.card ≤ k then faces γ a else 0 := by
  by_cases h : a.card ≤ k
  · rw [ite_eq_left h,faces,faces]
    apply sum_congr rfl
    intro i hi
    have e : (a.erase i).card < k := by have := card_erase_add_one hi;omega
    simp only [trunc,unop_op,ite_eq_left e]
  · rw [ite_eq_right h,faces]
    apply Finset.sum_eq_zero
    intro i hi
    have e : ¬(a.erase i).card < k := by have := card_erase_add_one hi;omega
    simp only [trunc,unop_op,ite_eq_right e,smul_zero]

def layer (k : ℕ) (γ : Cube ι → Form X) :=
  ∑ a ∈ (univ : Finset ι).powersetCard k, coeff g univ a * faces γ a

include hg in
theorem truncate_mix {k : ℕ} (pk : 0 < k) (γ : Cube ι → Form X) (α : Form X)
    (start : d (γ Cube.empty) = α)
    (unit : coeff g univ ∅ * α = α)
    (cancel : ∀ a : Finset ι, a.Nonempty → a.card < k → coeff g univ a * defect γ (op a) = 0) :
    α - d (mix g (trunc k γ)) = -layer g k γ := by
  have h : d (mix g (trunc k γ)) = α + layer g k γ := by
    rw [diff_mix g hg,layer]
    have un : (univ : Finset ι).powersetCard k = univ.filter (fun a : Finset ι => a.card = k) := by
      ext; simp
    rw [un,sum_filter,← Finset.sum_ite_eq' (s := univ) (a := (∅ : Finset ι)) (b := fun _ => α) |>.trans
      (ite_eq_left (mem_univ _)),← sum_add_distrib]
    apply sum_congr rfl
    intro a _
    rw [faces_congr]
    by_cases h0 : a = ∅
    · subst a
      have E : d (γ (op ∅)) = α := start
      simpa [trunc,faces,E,pk,pk.ne',unit]
    rw [ite_eq_right h0]
    rcases lt_trichotomy a.card k with lt | eq | gt
    · simp only [ite_eq_left lt.le,trunc,unop_op,ite_eq_left lt,ite_eq_right lt.ne,zero_add]
      exact cancel a (nonempty_iff_ne_empty.mpr h0) lt
    · simp [trunc,eq]
    · simp [trunc,gt.not_ge,gt.not_gt,gt.ne']
  rw [h,sub_add_cancel_left]

#print axioms truncate_mix
end AbsoluteHodge.Bridge.Disk.Shore.Weights
