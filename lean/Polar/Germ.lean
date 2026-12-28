module

public import Mathlib.Basic.Complex.Basic
public import Mathlib.LinearAlgebra.BilinearForm.Basic
public import Mathlib.Order.Filter.Basic

/-! Eliminate the orbit differences using polarization. The action need only
preserve the form eventually. No inverse or continuity of the operators,
and no compatibility with complex conjugation, are required. -/

public section
namespace AbsoluteHodge.Polar
open Filter

variable {G M : Type*} [AddCommGroup M] [Module ℂ M]
  {l : Filter G} {A : G → M → M} {x : M} {P F₀ F₁ : Submodule ℂ M}
  {c : M → M} {B : M →ₗ[ℂ] M →ₗ[ℂ] ℂ}

/-- A complex local fixed vector in the hull of the orbit differences
is orthogonal to the full hull, including its own conjugate if present. -/
theorem radical_of_fixed
    (hull : ∀ S : Submodule ℂ M, P ≤ S ↔ ∀ᶠ g in l, A g x - x ∈ S)
    (iso : ∀ᶠ g in l, ∀ u w, B (A g u) (A g w) = B u w)
    {y : M} (hy : ∀ᶠ g in l, A g y = y) :
    ∀ z ∈ P, B z y = 0 := by
  have h : P ≤ LinearMap.ker (B.flip y) := by
    apply (hull _).mpr
    filter_upwards [iso, hy] with g hg hgy
    change B (A g x - x) y = 0
    have hi := hg x y
    rw [hgy] at hi
    rw [map_sub, LinearMap.sub_apply, hi, sub_self]
  exact fun _ hz => h hz

/-- The conclusion of the polarized orbit argument. The witness can be
complex, since the test uses both it and its conjugate. -/
theorem fixed_of_polarized_hull
    (hull : ∀ S : Submodule ℂ M, P ≤ S ↔ ∀ᶠ g in l, A g x - x ∈ S)
    (le : P ≤ F₀)
    (find : Disjoint P F₁ → P ≠ ⊥ → ∃ y ∈ P, y ≠ 0 ∧ ∀ᶠ g in l, A g y = y)
    (bar : ∀ y ∈ P, c y ∈ P)
    (orth : ∀ u ∈ F₀, ∀ w ∈ F₁, B u w = 0)
    (pos : ∀ y ∈ P, y ∈ F₀ → c y ∈ F₀ → y ≠ 0 → B (c y) y ≠ 0)
    (iso : ∀ᶠ g in l, ∀ u w, B (A g u) (A g w) = B u w) :
    ∀ᶠ g in l, A g x = x := by
  have hd : Disjoint P F₁ := by
    apply Submodule.disjoint_def.mpr
    intro y hy h₁
    by_contra hn
    exact pos y hy (le hy) (le (bar y hy)) hn (orth _ (le (bar y hy)) _ h₁)
  have hz : P = ⊥ := by
    by_contra hn
    obtain ⟨y, hy, ne, fixed⟩ := find hd hn
    exact pos y hy (le hy) (le (bar y hy)) ne
      (radical_of_fixed hull iso fixed _ (bar y hy))
  filter_upwards [(hull ⊥).mp hz.le] with g hg
  exact sub_eq_zero.mp hg

end AbsoluteHodge.Polar
