module
public import OAI.NumberTheory.Transcendence.IteratedPeriods.HodgeLengthEstimates
public import OAI.NumberTheory.Transcendence.IteratedPeriods.PolarizedFlagFrames

/-! Comparison with a fixed bilinear form. Only its product with the
Weil operator has to be positive definite in each fiber. -/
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

private theorem fixed_coordinates {d : J → ℤ} {S : Mat J}
    (s : PolarizedFlagFrame Q G d S) (y : J → ℂ) :
    Q.lengthSq G y = ∑ i, ‖star (S *ᵥ Pi.single i 1) ⬝ᵥ Q.H G *ᵥ y‖ ^ 2 := by
  obtain ⟨u,rfl⟩ := mat_surj s.isUnit y
  have e : star u ⬝ᵥ u = ((∑ i, ‖u i‖ ^ 2 : ℝ) : ℂ) := by
    simp only [dotProduct,Pi.star_apply,Complex.ofReal_sum,Complex.ofReal_pow]
    exact Finset.sum_congr rfl fun _ _ => Complex.conj_mul' _
  simp only [Pairing.lengthSq,adjoint_dot,mulVec_mulVec,←Matrix.mul_assoc,s.metric,one_mulVec]
  rw [e,Complex.norm_real,Real.norm_of_nonneg (by positivity)]
  simp

private theorem fixed_trace {d : J → ℤ} {S : Mat J}
    (s : PolarizedFlagFrame Q G d S) {K : Mat I} (p : K.PosDef)
    (adj : Eᴴ * K = Q.H G * D) :
    ∑ i, ‖star (E *ᵥ S *ᵥ Pi.single i 1) ⬝ᵥ K *ᵥ (E *ᵥ S *ᵥ Pi.single i 1)‖ = (trace (D * E)).re := by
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
  have pos := p.posSemidef.dotProduct_mulVec_nonneg w
  have e : ‖star w ⬝ᵥ K *ᵥ w‖ = (star w ⬝ᵥ K *ᵥ w).re := by
    have z : star w ⬝ᵥ K *ᵥ w = (((star w ⬝ᵥ K *ᵥ w).re : ℝ) : ℂ) := by
      exact Complex.ext rfl pos.2.symm
    exact (congrArg (fun u : ℂ => ‖u‖) z).trans ((Complex.norm_real _).trans (Real.norm_of_nonneg pos.1))
  change ‖star w ⬝ᵥ K *ᵥ w‖ = _
  rw [e]
  unfold w
  rw [star_mulVec,←dotProduct_mulVec,mulVec_mulVec,adj,adjoint_dot]
  simp only [L,mulVec_mulVec,Matrix.mul_assoc]
  simp

theorem fixed_adjoint {K : Mat I} (p : K.PosDef) (q : Q.Positive G)
    (adj : Eᴴ * K = Q.H G * D) (x : I → ℂ) :
    Q.lengthSq G (D *ᵥ x) ≤ (trace (D * E)).re * ‖star x ⬝ᵥ K *ᵥ x‖ := by
  obtain ⟨d,S,s⟩ := PolarizedFlagFrame.of_positive q
  rw [fixed_coordinates s,←fixed_trace s p adj,Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i _
  have e := norm_pairing_sq_le p.posSemidef (E *ᵥ S *ᵥ Pi.single i 1) x
  conv_lhs at e => rw [star_mulVec,←dotProduct_mulVec,mulVec_mulVec,adj,←mulVec_mulVec]
  exact e

theorem fixed_bound (B : Mat J) (Q : Pairing J) :
    ∃ c : ℝ, 0 < c ∧ ∀ G, Q.Positive G → (B * Q.C G).PosDef → ∀ x : J → ℂ,
      Q.lengthSq G x ≤ c * ‖star x ⬝ᵥ (B * Q.C G) *ᵥ x‖ := by
  let A := (Q.Q * B⁻¹)ᴴ
  refine ⟨max 1 (trace (1 * A)).re,lt_of_lt_of_le one_pos (le_max_left ..),?_⟩
  intro G g h x
  have u : IsUnit B := isUnit_of_mul_isUnit_left h.isUnit
  have adj : Aᴴ * (B * Q.C G) = Q.H G * 1 := by
    rw [show A = (Q.Q * B⁻¹)ᴴ from rfl,conjTranspose_conjTranspose,Matrix.mul_assoc,
      ← Matrix.mul_assoc B⁻¹,mat_inv_mul u,one_mul,Pairing.H,mul_one]
  have eq := fixed_adjoint h g adj x
  rw [one_mulVec] at eq
  exact eq.trans (mul_le_mul_of_nonneg_right (le_max_right ..) (norm_nonneg _))

#print axioms fixed_bound
end AbsoluteHodge.Bridge.Disk.Shore
