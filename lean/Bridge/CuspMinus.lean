module
public import Bridge.CuspGeneric
public import Bridge.OrbitRealMarkedShift

/-! Pass to the vanishing block only after specialization.
The involution is on central cohomology alone. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.Disk.Shore
open Matrix Layers.Front
open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems Puiseux
open scoped Kronecker
set_option maxHeartbeats 1300000
variable {p : ℕ} [Fact p.Prime] {H : Hall} {C : Cage H} {T : C.TangentialMarking}
    {I J K N : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    [Fintype K] [DecidableEq K] [Fintype N] [DecidableEq N]
    {Y : HodgeSystem p C.W J} {V : HodgeSystem p C.W K}
    {d : ℤ} (q : (Y.tensor (HodgeSystem.tate p C.W d)).Map V)

omit [DecidableEq I] in
theorem projected_mul (B : Matrix J I ℚ) (x : I × Unit → ℚ) :
    projected q B *ᵥ x = q.β *ᵥ fun j => (B *ᵥ fun i => x (i,())) j.1 := by
  rw [projected,← mulVec_mulVec]
  congr 1
  funext ⟨j,⟨⟩⟩
  simp [Matrix.mulVec,dotProduct,Fintype.sum_prod_type]

omit [DecidableEq N] in
theorem projected_injective (P : Matrix J N ℚ) (ι : Matrix N I ℚ)
    (τ : (N → ℚ) →ₗ[ℚ] (N → ℚ))
    (sp : Function.Injective P.mulVec) (inc : Function.Injective ι.mulVec)
    (minus : ∀ x, τ (ι *ᵥ x) = -(ι *ᵥ x))
    (ambient : ∀ y : J → ℚ, q.β *ᵥ (fun j => y j.1) = 0 →
      ∃ a, τ a = a ∧ P *ᵥ a = y) :
    Function.Injective (projected q (P * ι)).mulVec := by
  intro x y eq
  have z : projected q (P * ι) *ᵥ (x - y) = 0 := by rw [mulVec_sub,eq,sub_self]
  rw [projected_mul,← mulVec_mulVec] at z
  let v := fun i => (x - y) (i,())
  obtain ⟨a,ha,e⟩ := ambient (P *ᵥ ι *ᵥ v) z
  have ea : a = ι *ᵥ v := sp e
  rw [ea,minus] at ha
  have h0 : ι *ᵥ v = 0 := by
    ext i
    have b := congrFun ha i
    simp only [Pi.neg_apply] at b
    change _ = (0 : ℚ)
    linarith
  have hv : v = 0 := inc (h0.trans (mulVec_zero _).symm)
  funext ⟨i,⟨⟩⟩
  exact sub_eq_zero.mp (congrFun hv i)

theorem projected_fixed (B : Matrix J I ℚ)
    (h : (T.mon Y.toArithmeticSystem).val * B = B) :
    (T.mon V.toArithmeticSystem).val * projected q B = projected q B := by
  obtain ⟨z,hz⟩ := C.exists_good T.cusp H.zero
  rw [T.mon_shift _ hz] at h ⊢
  apply Matrix.ext_of_mulVec_single
  intro i
  rw [← mulVec_mulVec,projected_mul,mulVec_mulVec,Projection.commutes q,
    ← mulVec_mulVec,unit_vec]
  simp only [mulVec_mulVec,h]

#print axioms projected_injective
#print axioms projected_fixed
end AbsoluteHodge.Bridge.Disk.Shore
