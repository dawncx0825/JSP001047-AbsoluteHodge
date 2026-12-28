module
public import OAI.NumberTheory.Transcendence.Geo.An.CP
public import OAI.NumberTheory.Transcendence.Geo.Analytic.FormFun

/-! Squared norm of a single homogeneous coordinate, globally smooth
including along the hyperplane at infinity. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.Disk.Shore.Hyperplane
open AlgebraicGeometry PSpace OAI.NumberTheory.Transcendence Analytic
open Set Filter Topology
open TopologicalSpace (Opens)
open scoped ComplexConjugate
set_option maxHeartbeats 1800000
variable {ι : Type} [Fintype ι] {x : CP ι} {i j : ι}

def patch (i : ι) : Opens (CP ι) := ⟨{x | InChart x i},CP.isOpen_inChart i⟩

def size (i : ι) (x : CP ι) : ℝ := ∑ a, Complex.normSq (normVec i x a)

theorem size_pos (hi : InChart x i) : 0 < size i x := by
  apply Finset.sum_pos' (fun a _ => Complex.normSq_nonneg _)
  exact ⟨i,Finset.mem_univ _,by rw [hi.normVec_self,map_one];exact zero_lt_one⟩

theorem scale_size (hi : InChart x i) (hj : InChart x j) :
    Complex.normSq (normVec j x i) * size i x = size j x := by
  rw [size,size,Finset.mul_sum]
  exact Finset.sum_congr rfl fun a _ => by rw [← map_mul,hj.rep.mul_normVec hi]

open Classical in
def weight (i : ι) (x : CP ι) : ℝ := if InChart x i then (size i x)⁻¹ else 0

theorem weight_pos (hi : InChart x i) : 0 < weight i x := by
  rw [weight,ite_eq_left hi]
  exact inv_pos.mpr (size_pos hi)

theorem weight_iff : weight i x ≠ 0 ↔ InChart x i := by
  by_cases h : InChart x i
  · exact iff_of_true (weight_pos h).ne' h
  · simp [weight,h]

theorem weight_nonneg (i : ι) (x : CP ι) : 0 ≤ weight i x := by
  by_cases h : InChart x i
  · exact (weight_pos h).le
  · simp [weight,h]

theorem scale_weight (i : ι) (hj : InChart x j) :
    weight i x = Complex.normSq (normVec j x i) * weight j x := by
  by_cases hi : InChart x i
  · have nz : Complex.normSq (normVec j x i) ≠ 0 :=
      (Complex.normSq_pos.mpr (hj.rep.inChart_iff.mp hi).ne_zero).ne'
    rw [weight,weight,ite_eq_left hi,ite_eq_left hj,← scale_size hi hj,mul_inv_rev,
      mul_left_comm,mul_inv_cancel₀ nz,mul_one]
  · have e : normVec j x i = 0 := by
      by_contra h
      exact hi (hj.rep.inChart_iff.mpr (isUnit_iff_ne_zero.mpr h))
    simp [weight,hi,e]

theorem complex_weight (i : ι) (hj : InChart x j) :
    (weight i x : ℂ) = normVec j x i * conj (normVec j x i) * (weight j x : ℂ) := by
  rw [scale_weight i hj,Complex.ofReal_mul,Complex.mul_conj]

theorem patch_smooth (i : ι) : SmoothOn (fun x => (weight i x : ℂ)) (patch i : Set (CP ι)) := by
  intro x hx
  have hi : InChart x i := hx
  have h : SmoothAt (fun y => (size i y : ℂ)) x := by
    simp only [size,Complex.ofReal_sum,← Complex.mul_conj]
    exact RegAt.sum (fun j _ => ((CP.regAt_normVec hi).apply j).mul
      (((CP.regAt_normVec hi).apply j).conj))
  have p : (size i x : ℂ) ≠ 0 := by exact_mod_cast (size_pos hi).ne'
  refine (h.inv p).congr ?_
  filter_upwards [CP.eventually_inChart hi] with y hy
  rw [weight,ite_eq_left hy,Complex.ofReal_inv]

theorem smooth (i : ι) (x : CP ι) : SmoothAt (fun y => (weight i y : ℂ)) x := by
  obtain ⟨j,hj⟩ := exists_inChart x
  have h : SmoothAt (fun y => normVec j y i) x := (CP.regAt_normVec hj).apply i
  refine ((h.mul h.conj).mul (patch_smooth j hj)).congr ?_
  exact (CP.eventually_inChart hj).mono fun y hy => (complex_weight i hy).symm

#print axioms smooth
end AbsoluteHodge.Bridge.Disk.Shore.Hyperplane
