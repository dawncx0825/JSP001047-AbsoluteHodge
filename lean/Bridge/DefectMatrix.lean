module
public import Bridge.DefectRealFrame
public import Bridge.DefectOrth
public import Bridge.DefectDiskInput

/-! A real Betti frame presents the symmetrized Weyl pairing by one Hermitian
matrix. No symmetry hypothesis on the original pairing is needed. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.Disk
open OAI.NumberTheory.BirchSwinnertonDyer BSD Common Plate Sing
open scoped Common.Analytic ComplexConjugate ComplexOrder Matrix

theorem real_matrix {ι : Type} [Fintype ι] (L : LinearMap.BilinForm ℂ (ι → ℂ))
    (hr : ∀ x y, L (star x) (star y) = conj (L x y)) :
    ∃ B : Matrix ι ι ℂ, B.IsHermitian ∧ ∀ x y, x ⬝ᵥ (B *ᵥ y) = L x y + L y x := by
  classical
  refine ⟨LinearMap.BilinForm.toMatrix' (L + L.flip),?_,?_⟩
  · apply Matrix.ext
    intro i j
    rw [Matrix.conjTranspose_apply,LinearMap.BilinForm.toMatrix'_apply,
      LinearMap.BilinForm.toMatrix'_apply]
    let v : ι → ι → ℂ := fun i => Pi.single i 1
    have hv (i : ι) : star (v i) = v i := by simp [v,Pi.star_single]
    change conj (L (v j) (v i) + L (v i) (v j)) = L (v i) (v j) + L (v j) (v i)
    rw [map_add,← hr,← hr,hv,hv,add_comm]
  · intro x y
    rw [← Matrix.toBilin'_apply',Matrix.toBilin'_toMatrix']
    rfl

variable {R : Type} [CommRing R] (X : QP R) (h : X.Proj) {d : ℕ} (hd : X.Dim d)
    (s : R →+* ℂ) [CompactSpace (X.space.pt s)] (g : Kahler (X.scene s))
    (p : ℤ) {ι : Type} [Fintype ι] (e : (X.B s ℂ).slice (2*p) ≃ₗ[ℂ] (ι → ℂ))
    (he : ∀ x, e (conjugate X s (2*p) x) = star (e x))

omit [CompactSpace (X.space.pt s)] [Fintype ι] in
include he in
theorem symm_star (x : ι → ℂ) : e.symm (star x) = conjugate X s (2*p) (e.symm x) := by
  apply e.injective
  rw [he,LinearEquiv.apply_symm_apply,LinearEquiv.apply_symm_apply]

def frameWeyl : LinearMap.BilinForm ℂ (ι → ℂ) :=
  let t := ((X.B s ℂ).sliceSubmodule ℂ (2*p)).subtype.comp e.symm.toLinearMap
  (weylForm X s p g h hd).compl₁₂ t t

omit [Fintype ι] in
include he in
theorem frameWeyl_real (x y : ι → ℂ) :
    frameWeyl X h hd s g p e (star x) (star y) = conj (frameWeyl X h hd s g p e x y) := by
  change weylForm X s p g h hd (e.symm (star x)).val (e.symm (star y)).val = _
  rw [symm_star X s p e he,symm_star X s p e he]
  exact weyl_real X h hd s g p _ _

end AbsoluteHodge.Bridge.Disk
