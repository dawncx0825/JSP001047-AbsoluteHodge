module
public import Bridge.ReadingWedge

/-! A partition product with one differentiated cutoff on each selected axis. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.Disk.Shore.Weights
open OAI.NumberTheory.Transcendence Analytic Form
open CategoryTheory Opposite Finset
set_option maxHeartbeats 1600000
variable {X : Type} [TopologicalSpace X] [Plots X] {ι : Type} [LinearOrder ι]
    (g : ι → Form X) (hg : ∀ i, (g i).HasDeg 0)

theorem bottom_sign {i : ι} {a : Finset ι} (h : ∀ j ∈ a, i < j) :
    Cube.sign (op a) i = 1 := by
  have E : a.filter (· < i) = ∅ := Finset.filter_eq_empty_iff.mpr
    fun j hj => (h j hj).not_gt
  simp [Cube.sign,E]

theorem insert_sign {i j : ι} {a : Finset ι} (hn : i ∉ a) (h : i < j) :
    Cube.sign (op (insert i a)) j = -Cube.sign (op a) j := by
  have e := Cube.sign_erase (a := op (insert i a)) (j := i) (mem_insert_self ..) j
  rw [ite_eq_left h,show Cube.erase (op (insert i a)) i = op a from congrArg op (erase_insert hn)] at e
  rw [e,neg_neg]

include hg in
theorem coeff_d (s a : Finset ι) (ha : a ⊆ s) :
    d (coeff g s a) =
      ∑ i ∈ s \ a, Cube.sign (op a) i • coeff g s (insert i a) := by
  induction s using Finset.induction_on_min generalizing a with
  | empty =>
    obtain rfl := Finset.subset_empty.mp ha
    simp [coeff,d_one]
  | insert i s l ih =>
    have hn : i ∉ s := fun hi => lt_irrefl _ (l i hi)
    by_cases hi : i ∈ a
    · let b := a.erase i
      have nb : i ∉ b := notMem_erase _ _
      have eq : a = insert i b := (insert_erase hi).symm
      have le : b ⊆ s := by
        intro j hj
        exact (mem_insert.mp (ha (mem_of_mem_erase hj))).resolve_left (mem_erase.mp hj).1
      rw [eq,cons_coeff g l,ite_eq_left (mem_insert_self ..),ignore g hn,
        d_mul,d_d,zero_mul,zero_add,(hg i).d.sign_odd (by exact odd_one),ih b le,mul_sum]
      have E : insert i s \ insert i b = s \ b := by
        ext j
        by_cases hj : j = i
        · simp [hj,hn]
        · simp [hj]
      rw [E]
      apply sum_congr rfl
      intro j hj
      rw [insert_sign nb (l j (mem_sdiff.mp hj).1),insert_comm j i b,cons_coeff g l,
        ite_eq_left (mem_insert_self ..),ignore g hn,neg_smul,neg_mul,mul_smul_comm]
    · have le : a ⊆ s := fun j hj => (mem_insert.mp (ha hj)).resolve_left (by rintro rfl;contradiction)
      have E : insert i s \ a = insert i (s \ a) := by
        ext j
        by_cases hj : j = i
        · simp [hj,hi]
        · simp [hj]
      have nk : i ∉ s \ a := fun h => hn (mem_sdiff.mp h).1
      rw [cons_coeff g l,ite_eq_right hi,d_mul,(hg i).sign_even (by simp),ih _ le,mul_sum,E,
        sum_insert nk,bottom_sign (fun j hj => l j (le hj)),one_smul,cons_coeff g l,
        ite_eq_left (mem_insert_self ..), ignore g hn]
      congr 1
      apply sum_congr rfl
      intro j hj
      have ne : i ∉ insert j a := fun h => (mem_insert.mp h).elim
        (l j (mem_sdiff.mp hj).1).ne hi
      rw [cons_coeff g l,ite_eq_right ne,mul_smul_comm]

#print axioms coeff_d
end AbsoluteHodge.Bridge.Disk.Shore.Weights
