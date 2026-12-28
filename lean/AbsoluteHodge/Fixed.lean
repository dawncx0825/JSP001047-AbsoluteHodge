module

public import Mathlib.Basic.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Basic

/-! # Invariance of a finite orbit average -/

public section

namespace AbsoluteHodge

open Matrix

/-- Every member of a subgroup preserving a finite set fixes its mean. -/
theorem fixed_mean {n : Type} [Fintype n] [DecidableEq n]
    {H : Subgroup (GL n ℂ)} {s : Finset (n → ℂ)}
    (hs : ∀ g ∈ H, ∀ x ∈ s, g.val *ᵥ x ∈ s) {g : GL n ℂ} (hg : g ∈ H) :
    g.val *ᵥ ((s.card : ℂ)⁻¹ • ∑ x ∈ s, x) = (s.card : ℂ)⁻¹ • ∑ x ∈ s, x := by
  rw [mulVec_smul, mulVec_sum]
  congr 1
  refine Finset.sum_nbij' (fun x => g.val *ᵥ x) (fun x => g⁻¹.val *ᵥ x)
    (hs g hg) (hs _ (H.inv_mem hg)) ?_ ?_ (fun _ _ => rfl)
  · intro x _
    rw [mulVec_mulVec, Units.inv_mul, one_mulVec]
  · intro x _
    rw [mulVec_mulVec, Units.mul_inv, one_mulVec]

end AbsoluteHodge
