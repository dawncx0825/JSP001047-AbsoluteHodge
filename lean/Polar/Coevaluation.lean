module

public import Mathlib.LinearAlgebra.Contraction

/-! The inverse tensor of a perfect pairing, defined by contraction on the
second factor. This convention agrees with the contraction in BSD.P7.Box. -/

@[expose] public section

noncomputable section

namespace AbsoluteHodge.Polar

open TensorProduct Module

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

def tug (e : Dual K V) : V ⊗[K] V →ₗ[K] V :=
  (TensorProduct.rid ..).toLinearMap ∘ₗ TensorProduct.map .id e

@[simp] theorem tug_tmul (e : Dual K V) (x y : V) :
    tug e (x ⊗ₜ[K] y) = e y • x := rfl

theorem tug_map_isometry (B : V ≃ₗ[K] Dual K V) (A : V →ₗ[K] V)
    (h : ∀ x y, B (A x) (A y) = B x y) (a : V ⊗[K] V) (v : V) :
    tug (B (A v)) (TensorProduct.map A A a) = A (tug (B v) a) := by
  induction a using TensorProduct.inductionOn with
  | tmul x y => rw [map_tmul, tug_tmul, tug_tmul, h, map_smul]
  | add x y hx hy => simp only [map_add, hx, hy]

variable [FiniteDimensional K V]

/-- A tensor is determined by its contractions with all linear functionals. -/
def contractEquiv : V ⊗[K] V ≃ₗ[K] (Dual K V →ₗ[K] V) :=
  (TensorProduct.comm K V V).trans
    ((TensorProduct.congr (evalEquiv K V) (LinearEquiv.refl K V)).trans
      (dualTensorHomEquiv K (Dual K V) V))

theorem contractEquiv_apply (a : V ⊗[K] V) (e : Dual K V) :
    contractEquiv a e = tug e a := by
  induction a using TensorProduct.inductionOn with
  | tmul x y =>
    rw [contractEquiv, LinearEquiv.trans_apply, comm_tmul, LinearEquiv.trans_apply,
      congr_tmul, dualTensorHomEquiv, LinearEquiv.ofBijective_apply, dualTensorHom_apply]
    rfl
  | add x y hx hy => rw [map_add, LinearMap.add_apply, hx, hy, map_add]

variable (B : V ≃ₗ[K] Dual K V)

/-- The tensor representing the inverse of the perfect pairing. -/
def coevaluation : V ⊗[K] V := contractEquiv.symm B.symm.toLinearMap

@[simp] theorem tug_coevaluation (v : V) : tug (B v) (coevaluation B) = v := by
  rw [← contractEquiv_apply, coevaluation, LinearEquiv.apply_symm_apply]
  exact B.symm_apply_apply v

theorem coevaluation_unique {a : V ⊗[K] V} (ha : ∀ v, tug (B v) a = v) :
    a = coevaluation B := by
  apply contractEquiv.injective
  ext e
  obtain ⟨v, rfl⟩ := B.surjective e
  rw [contractEquiv_apply, ha, contractEquiv_apply, tug_coevaluation]

/-- The formulation with a variable tensor also applies after scalar extension. -/
theorem map_eq_of_tug {a : V ⊗[K] V} (ha : ∀ v, tug (B v) a = v)
    (A : V ≃ₗ[K] V) (h : ∀ x y, B (A x) (A y) = B x y) :
    TensorProduct.map A.toLinearMap A.toLinearMap a = a := by
  refine (coevaluation_unique B ?_).trans (coevaluation_unique B ha).symm
  intro v
  obtain ⟨x, rfl⟩ := A.surjective v
  exact (tug_map_isometry B A.toLinearMap h a x).trans (congrArg A (ha x))

theorem map_coevaluation (A : V ≃ₗ[K] V) (h : ∀ x y, B (A x) (A y) = B x y) :
    TensorProduct.map A.toLinearMap A.toLinearMap (coevaluation B) = coevaluation B :=
  map_eq_of_tug B (tug_coevaluation B) A h

/-- The contraction identity already implies nondegeneracy. Thus on extending
scalars we only need a bilinear map and an endomorphism preserving it. -/
theorem map_eq_of_tug_linear (D : V →ₗ[K] Dual K V) {a : V ⊗[K] V}
    (ha : ∀ v, tug (D v) a = v) (A : V →ₗ[K] V)
    (h : ∀ x y, D (A x) (A y) = D x y) :
    TensorProduct.map A A a = a := by
  have hd : Function.Injective D := by
    intro x y e
    exact (ha x).symm.trans ((congrArg (fun u => tug u a) e).trans (ha y))
  have hi : Function.Injective A := by
    intro x y e
    apply hd
    ext z
    rw [← h x z, ← h y z, e]
  exact map_eq_of_tug (LinearEquiv.ofInjectiveOfFinrankEq D hd Subspace.dual_finrank_eq.symm)
    ha (LinearEquiv.ofInjectiveEndo A hi) h

end AbsoluteHodge.Polar
