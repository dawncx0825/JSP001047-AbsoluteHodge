module
public import Bridge.KernelLattice
/-! Integral bases for a geometric kernel. -/
@[expose] public noncomputable section
set_option linter.unusedSectionVars false
namespace AbsoluteHodge.Bridge.Disk.KernelLattice
open Matrix Module OAI.NumberTheory.Transcendence Groups PeriodBounds.MarkedSystems
variable {I J K : Type} [DecidableEq I] [Fintype I] [DecidableEq J] [Fintype J]
  [DecidableEq K] [Fintype K]

variable {A : Matrix J I ℚ} (c : KernelLattice A K) {E : Type} [Field E] (e : ℚ →+* E)

abbrev block (g : GL I E) := c.proj.map e * g.val * c.inc.map e

theorem cancel : c.proj.map e * c.inc.map e = 1 := by
  rw [← Matrix.map_mul,c.split,Matrix.map_one] <;> simp

theorem inj : Function.Injective (c.inc.map e).mulVec := by
  intro x y eq
  have he := congrArg ((c.proj.map e).mulVec) eq
  rwa [mulVec_mulVec,mulVec_mulVec,c.cancel,one_mulVec,one_mulVec] at he

variable {e} {g a : GL I E} {h : GL J E} (r : h.val * A.map e = A.map e * g.val)

include r in
theorem preserved :
    c.inc.map e * c.block e g = g.val * c.inc.map e := by
  apply Matrix.ext_of_mulVec_single
  intro j
  have inv : g.val *ᵥ (c.inc.map e *ᵥ Pi.single j 1) ∈ (c.inc.map e).mulVecLin.range := by
    rw [c.mapped,LinearMap.mem_ker,mulVecLin_apply,mulVec_mulVec (M := A.map e),← r,
      ← mulVec_mulVec]
    have hz : A.map e *ᵥ (c.inc.map e *ᵥ Pi.single j 1) = 0 :=
      LinearMap.mem_ker.mp ((c.mapped e).le ⟨_,rfl⟩)
    rw [hz,mulVec_zero]
  obtain ⟨v,hv⟩ := inv
  rw [mulVecLin_apply] at hv
  rw [block,← mulVec_mulVec,← mulVec_mulVec,← mulVec_mulVec,← mulVec_mulVec,← hv,
    mulVec_mulVec (M := c.proj.map e),c.cancel,one_mulVec]

include r in
theorem block_mul (a : GL I E) :
    c.block e a * c.block e g = c.block e (a*g) := by
  unfold block at *
  rw [Matrix.mul_assoc _ (c.inc.map e),c.preserved r,Units.val_mul]
  simp only [Matrix.mul_assoc]

include r in
theorem reverse : h⁻¹.val * A.map e = A.map e * g⁻¹.val := by
  have t := congrArg (fun m => h⁻¹.val * m * g⁻¹.val) r
  rwa [← Matrix.mul_assoc,Units.inv_mul,Matrix.one_mul,Matrix.mul_assoc _ (A.map e * g.val),
    Matrix.mul_assoc (A.map e),Units.mul_inv,Matrix.mul_one,eq_comm] at t

theorem block_one : c.block e 1 = 1 := by
  rw [block,Units.val_one,Matrix.mul_one,c.cancel]

def act (g : GL I E) {h : GL J E} (r : h.val * A.map e = A.map e * g.val) : GL K E where
  val := c.block e g
  inv := c.block e g⁻¹
  val_inv := by rw [c.block_mul (reverse r),mul_inv_cancel,c.block_one]
  inv_val := by rw [c.block_mul r,inv_mul_cancel,c.block_one]

end AbsoluteHodge.Bridge.Disk.KernelLattice
