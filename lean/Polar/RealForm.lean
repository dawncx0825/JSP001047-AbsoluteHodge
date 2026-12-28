module

public import Mathlib.LinearAlgebra.TensorProduct.Pi
public import Mathlib.Algebra.Module.Rat
public import Mathlib.Algebra.Algebra.Rat
public import Mathlib.Basic.Complex.Basic
import Mathlib.Tactic.Ring

/-! Ordinary complex conjugation on the scalar extension of a rational space.
The action on orbit differences need not commute with this conjugation. -/

@[expose] public section

namespace AbsoluteHodge.Polar
open TensorProduct

variable {V : Type*} [AddCommGroup V] [Module ℚ V]

/-- Any semilinear conjugation fixing the rational vectors preserves every
complexified rational subspace. -/
theorem conj_mem_baseChange (c : ℂ ⊗[ℚ] V →ₛₗ[starRingEnd ℂ] ℂ ⊗[ℚ] V)
    (hc : ∀ v : V, c ((1 : ℂ) ⊗ₜ[ℚ] v) = (1 : ℂ) ⊗ₜ[ℚ] v)
    (P : Submodule ℚ V) {y : ℂ ⊗[ℚ] V} (hy : y ∈ P.baseChange ℂ) :
    c y ∈ P.baseChange ℂ := by
  rw [Submodule.baseChange_eq_span] at hy
  induction hy using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨v, hv, rfl⟩ := hx
    change c ((1 : ℂ) ⊗ₜ[ℚ] v) ∈ P.baseChange ℂ
    rw [hc]
    exact Submodule.tmul_mem_baseChange_of_mem _ hv
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add x y _ _ hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
  | smul a x _ hx => rw [map_smulₛₗ]; exact Submodule.smul_mem _ _ hx

/-- Conjugation squares to one by tensor induction. -/
theorem conj_involutive (c : ℂ ⊗[ℚ] V →ₛₗ[starRingEnd ℂ] ℂ ⊗[ℚ] V)
    (hc : ∀ v : V, c ((1 : ℂ) ⊗ₜ[ℚ] v) = (1 : ℂ) ⊗ₜ[ℚ] v) :
    Function.Involutive c := by
  intro x
  induction x using TensorProduct.inductionOn with
  | add x y hx hy => rw [map_add, map_add, hx, hy]
  | tmul z v =>
    have h : z ⊗ₜ[ℚ] v = z • ((1 : ℂ) ⊗ₜ[ℚ] v) := by rw [smul_tmul', smul_eq_mul, mul_one]
    rw [h, map_smulₛₗ, hc, map_smulₛₗ, hc]
    simp

variable {M : Type*} [AddCommGroup M] [Module ℂ M]

/-- For a complex bilinear form positive on the real vectors of F, the test
against the conjugate of a nonzero vector in F ∩ conjugate F cannot vanish.
The proof uses the real vectors y + c y and i • (y - c y). -/
theorem conj_pair_ne_zero (c : M →ₛₗ[starRingEnd ℂ] M) (hc : Function.Involutive c)
    (B : M →ₗ[ℂ] M →ₗ[ℂ] ℂ) (hs : ∀ u v, B u v = B v u)
    (F : Submodule ℂ M)
    (hp : ∀ x ∈ F, c x = x → x ≠ 0 → 0 < (B x x).re)
    {y : M} (hy : y ∈ F) (hcy : c y ∈ F) (hn : y ≠ 0) :
    B (c y) y ≠ 0 := by
  intro h
  by_cases he : c y = y
  · have hpos := hp y hy he hn
    rw [he] at h
    rw [h, Complex.zero_re] at hpos
    exact lt_irrefl _ hpos
  let u := y + c y
  let v := Complex.I • (y - c y)
  have hu : c u = u := by rw [show u = y + c y from rfl, map_add, hc y, add_comm]
  have hv : c v = v := by
    dsimp [v]
    rw [map_smulₛₗ, map_sub, hc y]
    simp [neg_smul, ← smul_neg, neg_sub]
  have hu0 : 0 ≤ (B u u).re := by
    by_cases h0 : u = 0
    · simp [h0]
    exact le_of_lt (hp u (F.add_mem hy hcy) hu h0)
  have hv0 : 0 < (B v v).re :=
    hp v (F.smul_mem _ (F.sub_mem hy hcy)) hv
      (by
        intro h0
        have h1 := congrArg (fun x : M => Complex.I • x) h0
        dsimp [v] at h1
        rw [smul_smul, Complex.I_mul_I, neg_one_smul, smul_zero, neg_eq_zero, sub_eq_zero] at h1
        exact he h1.symm)
  have hsum : B u u + B v v = 0 := by
    dsimp [u, v]
    rw [map_smul, map_smul, LinearMap.smul_apply, smul_smul, Complex.I_mul_I, neg_one_smul]
    simp only [
      map_add, map_sub, LinearMap.add_apply, LinearMap.sub_apply, hs y (c y), h]
    ring
  have hpos := add_pos_of_nonneg_of_pos hu0 hv0
  rw [← Complex.add_re, hsum, Complex.zero_re] at hpos
  exact lt_irrefl _ hpos

end AbsoluteHodge.Polar
