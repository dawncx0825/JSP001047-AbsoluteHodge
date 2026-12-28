module
public import OAI.NumberTheory.Transcendence.Exponential.Siegel.Form
public import Mathlib.RingTheory.Localization.FractionRing

/-! Finiteness of a positive level on a lattice detected by periods.
The integral homology module may have torsion. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge
open OAI.NumberTheory.Transcendence.Exponential.Siegel
open Module

variable {U A : Type} [AddCommGroup U] [Module ℝ U] [FiniteDimensional ℝ U]
  [AddCommGroup A] [Module.Finite ℤ A]

theorem finite_positive_period_level (Q : U →ₗ[ℝ] U →ₗ[ℝ] ℂ)
    (hq : ∀ x, x ≠ 0 → 0 < (Q x x).re)
    (P : U →ₗ[ℝ] A →ₗ[ℤ] ℂ) (hp : Function.Injective P)
    (c : ℝ) (d : ℂ) (hd : d ≠ 0) :
    {x | (Q x x).re = c ∧ ∀ a, ∃ z : ℤ, (z : ℂ) = d * P x a}.Finite := by
  classical
  let e := (Module.finBasis ℝ U).equivFun.symm
  let B := LinearMap.compl₂ (Q ∘ₗ e.toLinearMap) e.toLinearMap
  let B' := LinearMap.toContinuousLinearMap
    (LinearMap.toContinuousLinearMap.toLinearMap ∘ₗ B)
  obtain ⟨r,hr,hb⟩ := quad_lower_bound (isCompact_singleton (x := ()))
    (fun _ x => (B' x x).re)
    (by unfold Function.uncurry; fun_prop)
    (fun _ _ x hx => hq (e x) (by simpa using hx))
    (by intro _ _ a x; change (B (a • x) (a • x)).re = a ^ 2 * (B x x).re
        simp [sq, mul_assoc])
  have bound (x : U) (hx : (Q x x).re = c) : ‖e.symm x‖ ≤ Real.sqrt (c/r) := by
    have h : r * ‖e.symm x‖ ^ 2 ≤ (Q (e (e.symm x)) (e (e.symm x))).re :=
      hb () rfl (e.symm x)
    rw [e.apply_symm_apply,hx] at h
    exact Real.le_sqrt_of_sq_le ((le_div_iff₀' hr).mpr h)
  obtain ⟨s,hs⟩ := Module.Finite.fg_top (R := ℤ) (M := A)
  let f (x : U) (i : s) := P x i.val
  have inj : Function.Injective f := by
    intro x y h
    apply hp
    apply LinearMap.ext
    intro a
    have ha : a ∈ Submodule.span ℤ (s : Set A) := by rw [hs]; trivial
    exact Submodule.span_induction (p := fun z _ => P x z = P y z)
      (fun z hz => congrFun h ⟨z,hz⟩) (by simp)
      (by intros; simp_all only [map_add]) (by intros; simp_all only [map_smul]) ha
  let ev (i : s) : (A →ₗ[ℤ] ℂ) →ₗ[ℝ] ℂ :=
    {toFun := fun f => f i.val, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl}
  let L (i : s) := LinearMap.toContinuousLinearMap
    (((ev i) ∘ₗ P) ∘ₗ e.toLinearMap)
  apply Set.Finite.of_finite_image (f := f) _ inj.injOn
  apply (Set.Finite.pi' fun i : s =>
    (finite_int_bound (‖d‖ * (‖L i‖ * Real.sqrt (c/r)))).image
      (fun z : ℤ => d⁻¹ * (z:ℂ))).subset
  rintro _ ⟨x,⟨hx,ha⟩,rfl⟩ i
  obtain ⟨z,hz⟩ := ha i
  refine ⟨z,?_,by dsimp only; rw [hz,inv_mul_cancel_left₀ hd]⟩
  change ‖(z : ℝ)‖ ≤ _
  rw [Real.norm_eq_abs, ← Complex.norm_intCast, hz, norm_mul]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  have h : ‖P (e (e.symm x)) i‖ ≤ ‖L i‖ * ‖e.symm x‖ := (L i).le_opNorm _
  rw [e.apply_symm_apply] at h
  exact h.trans (mul_le_mul_of_nonneg_left (bound x hx) (norm_nonneg _))

theorem finite_period_denominator (φ : A →ₗ[ℤ] ℚ) :
    ∃ d : ℂ, d ≠ 0 ∧ ∀ a, ∃ z : ℤ, (z : ℂ) = d * (φ a : ℂ) := by
  obtain ⟨s,hs⟩ := Module.Finite.fg_top (R := ℤ) (M := A)
  obtain ⟨d,hd⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors ℤ)
    (fun i : s => φ i.val)
  refine ⟨d.val,by exact_mod_cast nonZeroDivisors.ne_zero d.property,?_⟩
  intro a
  have h : a ∈ Submodule.span ℤ (s : Set A) := by rw [hs]; trivial
  induction h using Submodule.span_induction with
  | mem a ha =>
    obtain ⟨z,hz⟩ := hd ⟨a,ha⟩
    refine ⟨z,?_⟩
    have eq : (z : ℚ) = d.val * φ a := by simpa [Algebra.smul_def] using hz
    exact_mod_cast eq
  | zero => exact ⟨0,by simp⟩
  | add a b _ _ ha hb =>
    obtain ⟨z,hz⟩ := ha
    obtain ⟨u,hu⟩ := hb
    exact ⟨z+u, by simp [hz,hu,mul_add]⟩
  | smul i a _ ha =>
    obtain ⟨z,hz⟩ := ha
    exact ⟨i*z,by simp [hz, zsmul_eq_mul, mul_left_comm]⟩

end AbsoluteHodge.Bridge
