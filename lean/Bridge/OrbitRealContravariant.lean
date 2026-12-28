module
public import Bridge.OrbitRealSpans
public import Bridge.OrbitRealHodge

/-! A flat rational polarization identifies a weight-zero variation and
its dual on Betti overlaps. Only Betti compatibility is used for dual
notes, so this does not require a new geometric presentation of the dual. -/
@[expose] public noncomputable section
set_option maxHeartbeats 600000
namespace AbsoluteHodge.Bridge.Disk
open Filter Topology Matrix OrbitFrame
open OAI.NumberTheory.Transcendence Groups PeriodBounds.MarkedSystems MumfordTate.Spec

variable {W : Hall} {I : Type} [DecidableEq I] [Fintype I] {p : ℕ} [Fact p.Prime]
    {V : HodgeSystem p W I} {B : Pairing I}
    (h : V.Polar 0 B) {A : Matrix I I ℚ} (ha : A.map (algebraMap ℚ ℂ) = B.Q)

include h in
theorem rational_polarization :
    ∃ A : Matrix I I ℚ, A.map (algebraMap ℚ ℂ) = B.Q ∧ IsUnit A := by
  have hr := h.rational
  rw [zpow_zero,one_smul] at hr
  obtain ⟨A,hA⟩ := isRationalPoint_matrix_iff_range.mp hr
  refine ⟨A,hA,(isUnit_iff_isUnit_det A).mpr (isUnit_iff_ne_zero.mpr ?_)⟩
  intro e
  have hd := (isUnit_iff_isUnit_det B.Q).mp B.isUnit
  apply hd.ne_zero
  rw [← hA,← RingHom.mapMatrix_apply,← RingHom.map_det,e,map_zero]

include h ha in
theorem rational_shift (x y : W.Mark) (e : W.loc x = W.loc y) :
    (V.dual.shift x y e).val * A = A * (V.shift x y e).val := by
  let T := V.shift x y e
  have ht : T.valᵀ * A * T.val = A := by
    apply Matrix.map_injective (algebraMap ℚ ℂ).injective
    have et : (T.valᵀ.map (algebraMap ℚ ℂ)) = (T.val.map (algebraMap ℚ ℂ))ᴴ := by
      ext i j; simp
    dsimp only
    rw [Matrix.map_mul,Matrix.map_mul,ha,et]
    exact h.isom x y e
  change T⁻¹.valᵀ * A = A * T.val
  calc
    _ = T⁻¹.valᵀ * (T.valᵀ * A * T.val) := by rw [ht]
    _ = _ := by rw [← Matrix.mul_assoc,← Matrix.mul_assoc,← transpose_mul,Units.mul_inv,
      transpose_one,one_mul]

include h ha in
theorem rational_dual_hodge (x : W.Mark) {v : I → ℤ}
    (hv : (V.fiber x).IsHodge (fun i => (v i : ℂ))) :
    (fun i => ((A *ᵥ (fun j => (v j : ℚ))) i : ℂ)) ∈ (V.dual.fiber x).F 0 := by
  let w := fun i => (v i : ℂ)
  have hw : star w = w := by ext; simp [w]
  have ha' := (h.anti x).2 1 w
  have hs : star w ∈ (V.fiber x).F (0 - 1 + 1) := by
    rw [hw,show (0:ℤ) - 1 + 1 = 0 by decide]
    exact hv.2.2
  have ew : (fun i => ((A *ᵥ (fun j => (v j : ℚ))) i : ℂ)) = B.Q *ᵥ w := by
    rw [← ha]; ext i; simp [mulVec,dotProduct,w]
  have hw' : star (B.Q *ᵥ w) = B.Q *ᵥ w := by rw [← ew];ext i;simp
  rw [ew]
  change B.Q *ᵥ w ∈ (V.fiber x).dual.F 0
  rw [MHS.dual_F,sub_zero,mem_dotPerp]
  intro u hu
  have e : star u ⬝ᵥ (B.Q *ᵥ w) = 0 := ha'.mp hs u hu
  rw [star_dotProduct,hw',star_eq_zero] at e
  exact e

include h ha in
theorem dual_keeps {v v' : I → ℤ} {d : ℚ} (hv : V.Keeps v)
    (hc : Clears (A *ᵥ (fun j => (v j : ℚ))) v' d) : V.dual.Keeps v' where
  invariant x y e := by
    have he : (fun i => (v' i : ℚ)) = d • (A *ᵥ (fun j => (v j : ℚ))) := funext hc.2
    rw [he,mulVec_smul,mulVec_mulVec,rational_shift h ha,← mulVec_mulVec,hv.invariant]
  hodge x := by
    refine ⟨isRationalPoint_pi_iff.mpr (fun i => isRationalPoint_iff.mpr ⟨(v' i : ℚ),by simp⟩),
      ?_,hodge_cleared hc (rational_dual_hodge h ha x (hv.hodge x))⟩
    change _ ∈ (V.fiber x).dual.W 0
    rw [MHS.dual_W,h.weight,ite_eq_right (by decide),dotPerp_bot]
    exact trivial

end AbsoluteHodge.Bridge.Disk
