module
public import OAI.NumberTheory.Transcendence.Geo.Analytic.FormCx
public import OAI.NumberTheory.Transcendence.MumfordTate.Refine.Sign

/-! A partition product with one differentiated cutoff on each selected axis. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.Disk.Shore.Weights
open OAI.NumberTheory.Transcendence Analytic Form
open CategoryTheory Opposite Finset
set_option maxHeartbeats 1600000
variable {X : Type} [TopologicalSpace X] [Plots X] {ι : Type} [LinearOrder ι]
    (g : ι → Form X) (hg : ∀ i, (g i).HasDeg 0)

def coeff (s a : Finset ι) : Form X :=
  ((s.sort (· ≤ ·)).map fun i => if i ∈ a then d (g i) else g i).prod

theorem cons_coeff {i : ι} {s : Finset ι} (h : ∀ j ∈ s, i < j) (a : Finset ι) :
    coeff g (insert i s) a = (if i ∈ a then d (g i) else g i) * coeff g s a := by
  have hn : i ∉ s := fun hi => lt_irrefl _ (h i hi)
  simp only [coeff,Finset.sort_insert _ (fun j hj => (h j hj).le) hn,List.map_cons,List.prod_cons]

theorem ignore {i : ι} {s : Finset ι} (h : i ∉ s) (a : Finset ι) :
    coeff g s (insert i a) = coeff g s a := by
  unfold coeff
  congr 1
  apply List.map_congr_left
  intro j hj
  have ne : j ≠ i := fun e => h (e ▸ (by simpa using hj : j ∈ s))
  simp [ne]

include hg in
theorem coeff_sign (s a : Finset ι) (ha : a ⊆ s) :
    Form.sign (coeff g s a) = Cx.sign a.card • coeff g s a := by
  induction s using Finset.induction_on_min generalizing a with
  | empty =>
    obtain rfl := Finset.subset_empty.mp ha
    simp [coeff]
  | insert i s l ih =>
    have hn : i ∉ s := fun hi => lt_irrefl _ (l i hi)
    rw [cons_coeff g l, map_mul]
    by_cases hi : i ∈ a
    · have e := insert_erase hi
      have le : a.erase i ⊆ s := by
        intro j hj
        exact (mem_insert.mp (ha (mem_of_mem_erase hj))).resolve_left (mem_erase.mp hj).1
      have E : coeff g s a = coeff g s (a.erase i) := by
        simpa only [e] using ignore g hn (a.erase i)
      have hc : (a.card:ℤ) = ((a.erase i).card:ℤ)+1 := by
        exact_mod_cast (card_erase_add_one hi).symm
      rw [ite_eq_left hi, E, ih _ le, (hg i).d.sign_odd (by exact odd_one),hc,
        Cx.sign_add_one,neg_smul,neg_mul, mul_smul_comm]
    · have le : a ⊆ s := fun j hj => (mem_insert.mp (ha hj)).resolve_left (by rintro rfl;contradiction)
      rw [ite_eq_right hi, ih _ le,(hg i).sign_even (by simp),mul_smul_comm]

#print axioms coeff_sign
end AbsoluteHodge.Bridge.Disk.Shore.Weights
