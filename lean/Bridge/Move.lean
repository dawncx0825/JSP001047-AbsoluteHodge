module
public import Bridge.Galois

/-! Transport local dyadic invariants along an arrow between algebraic points. -/
@[expose] public section
noncomputable section
namespace AbsoluteHodge.Bridge
open OAI.NumberTheory.BirchSwinnertonDyer
open BSD Plate ExtQ Rzn Module Filter Sing AbsoluteHodge.Polar
open scoped Topology

variable {K : Type} [Field K] [Algebra ℚ K] [FiniteDimensional ℚ K]

theorem open_fixer (c : K →ₐ[ℚ] Qbar) :
    ∀ᶠ t in 𝓝 (1 : GalAbs ℚ), t ∈ fixer c.toRingHom := by
  have : FiniteDimensional ℚ c.fieldRange :=
    Module.Finite.of_surjective c.rangeRestrict.toLinearMap c.rangeRestrict_surjective
  have h : ∀ᶠ t in 𝓝 (1 : GalAbs ℚ), t ∈ c.fieldRange.fixingSubgroup :=
    c.fieldRange.fixingSubgroup_isOpen.mem_nhds (Subgroup.one_mem _)
  filter_upwards [h] with t ht
  rw [mem_fixer]
  ext x
  exact (c.fieldRange.mem_fixingSubgroup_iff t).mp ht (c x) ⟨x,rfl⟩

variable (X : QP K) (p : ℕ) {b c : K →ₐ[ℚ] Qbar} {s : GalAbs ℚ}
local notation "i" => (2*(p:ℤ))

theorem fixed_passage (h : move s b.toRingHom = c.toRingHom)
    (x : (X.B (arch b.toRingHom) ℚ_[2]).slice i)
    (hx : ∀ᶠ t in 𝓝 (1 : GalAbs ℚ), cycl₂ t ^ (p:ℤ) •
      (X.gact b.toRingHom ℚ_[2] t).slice i x = x) :
    ∀ᶠ t in 𝓝 (1 : GalAbs ℚ), cycl₂ t ^ (p:ℤ) •
      (X.gact c.toRingHom ℚ_[2] t).slice i ((passage (.of X) ℚ_[2] h).slice i x) =
        (passage (.of X) ℚ_[2] h).slice i x := by
  have ht : Tendsto (fun t : GalAbs ℚ => s⁻¹*t*s) (𝓝 1) (𝓝 1) := by
    have he : Continuous (fun t : GalAbs ℚ => s⁻¹*t*s) := by fun_prop
    simpa using he.tendsto 1
  filter_upwards [open_fixer c, ht.eventually hx] with t ht he
  have hh := congrArg Subtype.val he
  have heq : cycl₂ (s⁻¹*t*s) = cycl₂ t := by
    rw [map_mul, map_mul, mul_comm (cycl₂ s⁻¹), mul_assoc, ← map_mul, inv_mul_cancel, map_one, mul_one]
  change cycl₂ (s⁻¹*t*s) ^ (p:ℤ) • X.gact b.toRingHom ℚ_[2] (s⁻¹*t*s) x.val = x.val at hh
  rw [heq] at hh
  apply Subtype.ext
  change cycl₂ t ^ (p:ℤ) • (Dia.of X).gact c.toRingHom ℚ_[2] t
    (passage (.of X) ℚ_[2] h x.val) = passage (.of X) ℚ_[2] h x.val
  rw [passage_square _ _ h ht]
  have lin (a : ℚ_[2]) (y) :
      passage (.of X) ℚ_[2] h (a • y) = a • passage (.of X) ℚ_[2] h y :=
    (Dia.of X).galAt_smul b.toRingHom qbarComplex.toRingHom (arch s.toAlgHom.toRingHom)
      (a := arch b.toRingHom) rfl (congrArg arch h) ℚ_[2] a y
  rw [← lin]
  exact congrArg (passage (.of X) ℚ_[2] h) hh

end AbsoluteHodge.Bridge
