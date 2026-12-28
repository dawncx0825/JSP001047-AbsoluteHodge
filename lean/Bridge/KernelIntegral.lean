module
public import Bridge.KernelAction
/-! Integral bases for a geometric kernel. -/
@[expose] public noncomputable section
set_option linter.unusedSectionVars false
namespace AbsoluteHodge.Bridge.Disk.KernelLattice
open Matrix Module OAI.NumberTheory.Transcendence Groups PeriodBounds.MarkedSystems
variable {I J K : Type} [DecidableEq I] [Fintype I] [DecidableEq J] [Fintype J]
  [DecidableEq K] [Fintype K]

variable {A : Matrix J I ℚ} (c : KernelLattice A K) {E : Type} [Field E] (e : ℚ →+* E)

variable {e} {g : GL I E} {h : GL J E} (r : h.val * A.map e = A.map e * g.val)
    {R : Type} [CommRing R] (φ : R →+* E)

private theorem base_inc :
    (c.i.map (algebraMap ℤ R)).map φ = c.inc.map e := by
  ext i j; simp [inc]

private theorem base_proj :
    (c.l.map (algebraMap ℤ R)).map φ = c.proj.map e := by
  ext i j; simp [proj]

private theorem base_act (M : GL I R) (hg : GeneralLinearGroup.map φ M = g) :
    (c.l.map (algebraMap ℤ R) * M.val * c.i.map (algebraMap ℤ R)).map φ = c.block e g := by
  rw [Matrix.map_mul,Matrix.map_mul,c.base_inc,c.base_proj,← hg]
  rfl

theorem integral (hφ : Function.Injective φ) (M : GL I R) (hg : GeneralLinearGroup.map φ M = g) :
    ∃ u : GL K R, GeneralLinearGroup.map φ u = c.act g r := by
  let F := fun a : GL I R => c.l.map (algebraMap ℤ R) * a.val * c.i.map (algebraMap ℤ R)
  have hi : GeneralLinearGroup.map φ M⁻¹ = g⁻¹ := by rw [map_inv,hg]
  have q : (F M).map φ = c.block e g := c.base_act φ M hg
  have t : (F M⁻¹).map φ = c.block e g⁻¹ := c.base_act φ M⁻¹ hi
  refine ⟨⟨F M,F M⁻¹,?_,?_⟩,Units.ext q⟩
  · apply Matrix.map_injective hφ
    dsimp only
    rw [Matrix.map_mul,q,t,c.block_mul (reverse r),mul_inv_cancel,c.block_one,Matrix.map_one] <;> simp
  · apply Matrix.map_injective hφ
    dsimp only
    rw [Matrix.map_mul,t,q,c.block_mul r,inv_mul_cancel,c.block_one,Matrix.map_one] <;> simp

end AbsoluteHodge.Bridge.Disk.KernelLattice
