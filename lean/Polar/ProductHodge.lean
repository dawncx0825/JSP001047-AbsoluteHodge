module

public import Polar.Opposed
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Rzn.Sum

/-! Separation of the first two filtration steps on a product of two
weight-zero twists. Each projection sends a rational subspace to a rational
subspace, even when the subspace is not a product. -/

public section
namespace AbsoluteHodge.Polar

open OAI.NumberTheory.BirchSwinnertonDyer
open BSD Plate ExtQ Rzn TensorProduct Sing

theorem disjoint_prod_of_disjoint {V W : Type} [AddCommGroup V] [Module ℚ V]
    [AddCommGroup W] [Module ℚ W] (Y : Rzn V) (Z : Rzn W)
    (hY : ∀ P : Submodule ℚ V, P.baseChange ℂ ≤ Y.F 0 →
      Disjoint (P.baseChange ℂ) (Y.F 1))
    (hZ : ∀ P : Submodule ℚ W, P.baseChange ℂ ≤ Z.F 0 →
      Disjoint (P.baseChange ℂ) (Z.F 1))
    (P : Submodule ℚ (V × W)) (hP : P.baseChange ℂ ≤ (Y.prod Z).F 0) :
    Disjoint (P.baseChange ℂ) ((Y.prod Z).F 1) := by
  have h₁ := hY (P.map (LinearMap.fst ℚ V W))
  have h₂ := hZ (P.map (LinearMap.snd ℚ V W))
  rw [BC.bc_map] at h₁ h₂
  specialize h₁ (by
    rintro _ ⟨x, hx, rfl⟩
    exact ((prod_F Y Z 0).mp (hP hx)).1)
  specialize h₂ (by
    rintro _ ⟨x, hx, rfl⟩
    exact ((prod_F Y Z 0).mp (hP hx)).2)
  refine Submodule.disjoint_def.mpr ?_
  intro x hx hf
  obtain ⟨hf₁, hf₂⟩ := (prod_F Y Z 1).mp hf
  apply Rzn.prod_ext
  · rw [map_zero]
    exact Submodule.disjoint_def.mp h₁ _ ⟨x, hx, rfl⟩ hf₁
  · rw [map_zero]
    exact Submodule.disjoint_def.mp h₂ _ ⟨x, hx, rfl⟩ hf₂

variable {R : Type} [CommRing R] (X : QP R) (b : R →+* Qbar) (p q : ℕ)

local notation "V" => DG.slice (Betti (QP.pt X (arch b)) ℚ) (2 * (p : ℤ))
local notation "W" => DG.slice (Betti (QP.pt X (arch b)) ℚ) (2 * (q : ℤ))
local notation "Y" => weightZero X b p
local notation "Z" => weightZero X b q

theorem disjoint_weightZero_prod (hp : X.Proj) (P : Submodule ℚ (V × W))
    (hP : P.baseChange ℂ ≤ ((Y).prod (Z)).F 0) :
    Disjoint (P.baseChange ℂ) (((Y).prod (Z)).F 1) :=
  disjoint_prod_of_disjoint (Y) (Z) (disjoint_weightZero X b p hp)
    (disjoint_weightZero X b q hp) P hP

theorem hodge_weightZero_prod {v : V}
    (hv : emb ℂ v ∈ (X.realizeN b (2 * (p : ℤ))).F p) :
    emb ℂ (v, (0 : W)) ∈ ((Y).prod (Z)).F 0 := by
  rw [prod_F, baseChange_emb, baseChange_emb]
  exact ⟨hodge_weightZero X b p hv, by simp⟩

end AbsoluteHodge.Polar
