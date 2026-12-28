module
public import Bridge.OrbitRealPatch
public import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Tactic.Module

/-! Interpolation imposing a first-order jet at zero, a specified point
at one, and the full input at two, in any complex normed vector space. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.Disk
open Filter Topology
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] (A B D : E)

def residual : C(ℂ × E,E) :=
  ⟨fun z => (2 - z.1) • (D - A - B) +
    (z.1 - 1) • ((1/4 : ℂ) • (z.2 - A - (2 : ℂ) • B)),by fun_prop⟩

def blend : C(ℂ × E,E) :=
  ⟨fun z => A + z.1 • (B + z.1 • residual A B D z),by fun_prop⟩

theorem blend_two (y : E) : blend A B D (2,y) = y := by
  simp only [blend,residual,ContinuousMap.coe_mk]
  module

theorem blend_one (y : E) : blend A B D (1,y) = D := by
  simp only [blend,residual,ContinuousMap.coe_mk]
  module

theorem blend_zero (y : E) : blend A B D (0,y) = A := by simp [blend]

theorem blend_deriv {g : ℂ → E} (h : ContinuousAt g 0) :
    HasDerivAt (fun t => blend A B D (t,g t)) B 0 := by
  let u (t : ℂ) := B + t • residual A B D (t,g t)
  have hu : ContinuousAt u 0 := continuousAt_const.add (continuousAt_id.smul
    ((residual A B D).continuous.continuousAt.comp (continuousAt_id.prodMk_nhds h)))
  have ht := hu.tendsto
  rw [show u 0 = B by simp [u]] at ht
  apply hasDerivAt_iff_tendsto_slope_zero.mpr
  refine (tendsto_nhdsWithin_of_tendsto_nhds ht).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t (h : t ≠ 0)
  rw [zero_add,blend_zero]
  change u t = t⁻¹ • (A + t • u t - A)
  rw [add_sub_cancel_left,inv_smul_smul₀ h]

end AbsoluteHodge.Bridge.Disk
