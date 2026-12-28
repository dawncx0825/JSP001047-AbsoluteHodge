module
public import OAI.NumberTheory.Transcendence.IteratedPeriods.HodgeLengthEstimates
public import OAI.NumberTheory.Transcendence.IteratedPeriods.PolarizedFlagFrames

/-! The cost of a morphism between polarized fibres is bounded by
the trace of the composite with its adjoint, constant in flat markings. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.Disk.Shore
open Matrix
open OAI.NumberTheory.Transcendence
open IteratedPeriods IteratedPeriods.Monodromy MumfordTate.Spec
open scoped Matrix.Norms.Operator ComplexOrder
set_option maxHeartbeats 1600000
variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    {F : Filtration I} {G : Filtration J}
    {P : Pairing I} {Q : Pairing J} {D : Matrix J I ℂ} {E : Matrix I J ℂ}

private theorem length_coordinates {d : J → ℤ} {S : Mat J}
    (s : PolarizedFlagFrame Q G d S) (y : J → ℂ) :
    Q.lengthSq G y = ∑ i, ‖star (S *ᵥ Pi.single i 1) ⬝ᵥ Q.H G *ᵥ y‖ ^ 2 := by
  obtain ⟨u,rfl⟩ := mat_surj s.isUnit y
  have e : star u ⬝ᵥ u = ((∑ i, ‖u i‖ ^ 2 : ℝ) : ℂ) := by
    simp only [dotProduct,Pi.star_apply,Complex.ofReal_sum,Complex.ofReal_pow]
    exact Finset.sum_congr rfl fun _ _ => Complex.conj_mul' _
  simp only [Pairing.lengthSq,adjoint_dot,mulVec_mulVec,←Matrix.mul_assoc,s.metric,one_mulVec]
  rw [e,Complex.norm_real,Real.norm_of_nonneg (by positivity)]
  simp

private theorem adjoint_trace {d : J → ℤ} {S : Mat J}
    (s : PolarizedFlagFrame Q G d S) (p : P.Positive F)
    (adj : Eᴴ * P.H F = Q.H G * D) :
    ∑ i, P.lengthSq F (E *ᵥ S *ᵥ Pi.single i 1) = (trace (D * E)).re := by
  let L := Sᴴ * Q.H G
  have inv : S * L = 1 := by
    have a : L * S = 1 := s.metric
    exact mul_eq_one_comm.mp a
  have tr : trace (D * E) = trace (L * (D * E) * S) := by
    rw [trace_mul_comm (L * (D * E)) S,←Matrix.mul_assoc,inv,one_mul]
  rw [tr,trace,Complex.re_sum]
  apply Finset.sum_congr rfl
  intro i _
  let w := E *ᵥ S *ᵥ Pi.single i (1 : ℂ)
  have pos := p.posDef.posSemidef.dotProduct_mulVec_nonneg w
  have e : ‖star w ⬝ᵥ P.H F *ᵥ w‖ = (star w ⬝ᵥ P.H F *ᵥ w).re := by
    have z : star w ⬝ᵥ P.H F *ᵥ w = (((star w ⬝ᵥ P.H F *ᵥ w).re : ℝ) : ℂ) := by
      exact Complex.ext rfl pos.2.symm
    exact (congrArg (fun u : ℂ => ‖u‖) z).trans ((Complex.norm_real _).trans (Real.norm_of_nonneg pos.1))
  change ‖star w ⬝ᵥ P.H F *ᵥ w‖ = _
  rw [e]
  unfold w
  rw [star_mulVec,←dotProduct_mulVec,mulVec_mulVec,adj,adjoint_dot]
  simp only [L,mulVec_mulVec,Matrix.mul_assoc]
  simp

theorem metric_of_adjoint (p : P.Positive F) (q : Q.Positive G)
    (adj : Eᴴ * P.H F = Q.H G * D) (x : I → ℂ) :
    Q.lengthSq G (D *ᵥ x) ≤ (trace (D * E)).re * P.lengthSq F x := by
  obtain ⟨d,S,s⟩ := PolarizedFlagFrame.of_positive q
  rw [length_coordinates s,←adjoint_trace s p adj,Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i _
  have e := norm_pairing_sq_le p.posDef.posSemidef (E *ᵥ S *ᵥ Pi.single i 1) x
  conv_lhs at e => rw [star_mulVec,←dotProduct_mulVec,mulVec_mulVec,adj,←mulVec_mulVec]
  exact e

theorem metric_of_weil_map (p : P.Positive F) (q : Q.Positive G)
    (inter : D * P.C F = Q.C G * D) (x : I → ℂ) :
    Q.lengthSq G (D *ᵥ x) ≤ (trace (D * (P.Q⁻¹ * Dᴴ * Q.Q))).re * P.lengthSq F x := by
  refine metric_of_adjoint p q ?_ x
  rw [conjTranspose_mul,conjTranspose_mul,conjTranspose_conjTranspose,Q.herm.eq,
    conjTranspose_nonsing_inv,P.herm.eq,Pairing.H,Pairing.H,
    Matrix.mul_assoc,Matrix.mul_assoc,←Matrix.mul_assoc P.Q⁻¹,mat_inv_mul P.isUnit,one_mul,
    inter,Matrix.mul_assoc]

#print axioms metric_of_adjoint
#print axioms metric_of_weil_map
end AbsoluteHodge.Bridge.Disk.Shore
