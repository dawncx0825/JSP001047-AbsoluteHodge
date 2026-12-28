module

public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.Topology.Algebra.MvPolynomial
public import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
public import Mathlib.Analysis.Complex.Basic

/-! # Descent of an equation on a level locus

A complex equation on a set of points with coordinates in K yields a
nonzero equation over K. Continuity is used only on the resulting
polynomial, never on the arbitrary linear functional on ℂ. -/

@[expose] public section
namespace AbsoluteHodge

open MvPolynomial

variable (K : Type) [Field K] [Algebra K ℂ] {ι : Type}

def rationalCoords (S : Set (ι → ℂ)) : Set (ι → ℂ) :=
  {x | x ∈ S ∧ ∃ y : ι → K, x = (algebraMap K ℂ) ∘ y}

theorem descend_equation {P : MvPolynomial ι ℂ} (hp : P ≠ 0) :
    ∃ Q : MvPolynomial ι K, Q ≠ 0 ∧ ∀ y : ι → K,
      eval (algebraMap K ℂ ∘ y) P = 0 → eval y Q = 0 := by
  classical
  obtain ⟨d,hd⟩ := Finset.nonempty_iff_ne_empty.mpr (show P.support ≠ ∅ by simpa)
  obtain ⟨l,hl⟩ := Module.Projective.exists_dual_eq_one K (mem_support_iff.mp hd)
  let Q : MvPolynomial ι K := ∑ m ∈ P.support, monomial m (l (P.coeff m))
  refine ⟨Q, ?_, ?_⟩
  · have h : Q.coeff d = 1 := by
      simp [Q, coeff_monomial,hd,hl]
    exact fun h0 => by simp [h0] at h
  · intro y e
    have h := congrArg l e
    rw [eval_eq, map_sum, map_zero] at h
    unfold Q
    rw [map_sum]
    refine Eq.trans (Finset.sum_congr rfl fun m _ => ?_) h
    rw [eval_monomial, mul_comm (P.coeff m)]
    unfold Finsupp.prod
    rw [show (∏ i ∈ m.support, (algebraMap K ℂ ∘ y) i ^ m i) =
      algebraMap K ℂ (∏ i ∈ m.support, y i ^ m i) by simp, ← Algebra.smul_def,
      map_smul, smul_eq_mul, mul_comm]

theorem generic_avoids_level {S : Set (ι → ℂ)} {x : ι → ℂ}
    (hx : AlgebraicIndependent K x)
    (acc : x ∈ closure (rationalCoords K S))
    (P : MvPolynomial ι ℂ) (van : ∀ y ∈ S, eval y P = 0) :
    P = 0 := by
  by_contra hp
  obtain ⟨Q,hQ,hvan⟩ := descend_equation K hp
  let A := MvPolynomial.map (algebraMap K ℂ) Q
  have hz : eval x A = 0 := by
    apply (show closure (rationalCoords K S) ⊆ {z | eval z A = 0} from ?_) acc
    apply closure_minimal _ (isClosed_eq A.continuous_eval continuous_const)
    rintro _ ⟨hs,y,rfl⟩
    change eval _ (MvPolynomial.map _ Q) = 0
    have H : (eval (algebraMap K ℂ ∘ y)).comp (MvPolynomial.map (algebraMap K ℂ)) =
        (algebraMap K ℂ).comp (eval y) := by
      ext <;> simp
    exact (DFunLike.congr_fun H Q).trans (by simp [hvan y (van _ hs)])
  exact hQ (algebraicIndependent_iff.mp hx Q (by rwa [aeval_def, ← eval_map]))

end AbsoluteHodge
