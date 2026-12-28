module
public import Bridge.KernelPolar
public import Bridge.PolarVariation
/-! Integral bases for a geometric kernel. -/
@[expose] public noncomputable section
set_option linter.unusedSectionVars false
namespace AbsoluteHodge.Bridge.Disk
open Matrix Module OAI.NumberTheory.Transcendence Groups PeriodBounds.MarkedSystems
variable {I J K : Type} [DecidableEq I] [Fintype I] [DecidableEq J] [Fintype J]
  [DecidableEq K] [Fintype K]


variable {p : ℕ} [Fact p.Prime] {H : Hall} {X : HodgeSystem p H I} {Y : HodgeSystem p H J}

private theorem change_domain {Z : HodgeSystem p H I} (u : Z.Map Y) (e : Z = X) :
    ∃ v : X.Map Y, v.β = u.β := by
  subst Z
  exact ⟨_,rfl⟩

theorem integral_quotient (f : X.Map Y) (h : Y.IntegralVariation 0) :
    ∃ n : ℕ, ∃ V : HodgeSystem p H (Fin n), ∃ q : Y.Map V,
      q.Epi ∧ q.β.mulVecLin.ker = f.β.mulVecLin.range ∧ V.IntegralVariation 0 := by
  obtain ⟨n,⟨c⟩⟩ := kernel_lattice f.dual.β
  obtain ⟨q,hq⟩ := change_domain c.inclusion.dual (HodgeSystem.dual_twice Y)
  refine ⟨n,c.system.dual,q,?_,?_,inverse_variation (c.variation (inverse_variation h))⟩
  · unfold HodgeSystem.Map.Epi
    rw [hq]
    exact HodgeSystem.Map.epi_dual.mpr c.mono
  · rw [hq,HodgeSystem.Map.dual_β]
    have a : c.inclusion.β.mulVecLin.range = f.βᵀ.mulVecLin.ker := c.range
    have b : f.β.mulVecLin.range = dotPerp (f.βᵀ.mulVecLin.ker) := by
      rw [dotPerp_ker,transpose_transpose]
    rw [b,← a]
    apply le_antisymm <;> rw [← dotPerp_le_iff,dotPerp_ker,transpose_transpose,dotPerp_dotPerp]

end AbsoluteHodge.Bridge.Disk
