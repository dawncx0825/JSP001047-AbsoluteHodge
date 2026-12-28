module
public import Polar.Coevaluation
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.ExtQ.ExtQ

/-! Extension of the inverse tensor to the Betti coefficient fields. -/
@[expose] public section
noncomputable section
namespace AbsoluteHodge.Polar
open OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate
open TensorProduct Module ExtQ

variable (K : Type) [Field K] [CharZero K]
  {V : Type} [AddCommGroup V] [Module ℚ V]

def extended (B : V →ₗ[ℚ] Dual ℚ V) :
    K ⊗[ℚ] V →ₗ[K] Dual K (K ⊗[ℚ] V) :=
  (LinearMap.llcomp K _ _ _ (aug K).toLinearMap) ∘ₗ ext₂ K B

theorem extended_apply (B : V →ₗ[ℚ] Dual ℚ V) (x y : K ⊗[ℚ] V) :
    extended K B x y = aug K (ext₂ K B x y) := rfl

theorem extended_row (B : V →ₗ[ℚ] Dual ℚ V) (x : V) :
    extended K B (emb K x) = BC.row (B x) := by
  apply LinearMap.ext
  intro y
  induction y using induction_emb with
  | emb => simp [extended_apply]
  | add => simp [*]
  | smul => simp [*]

theorem extended_symm (B : V →ₗ[ℚ] Dual ℚ V) (hs : ∀ u v, B u v = B v u)
    (x y : K ⊗[ℚ] V) : extended K B x y = extended K B y x := by
  induction x using induction_emb <;> try simp only [map_add, LinearMap.add_apply, map_smul, LinearMap.smul_apply, *]
  induction y using induction_emb <;> try simp only [map_add, LinearMap.add_apply, map_smul, LinearMap.smul_apply, *]
  simp [extended_apply, hs]

theorem tug_cross (e : Dual ℚ V) (a : V ⊗[ℚ] V) :
    tug (BC.row (K := K) e) ((cross K V V).symm (emb K a)) = emb K (tug e a) := by
  induction a using TensorProduct.inductionOn with
  | add => simp [*]
  | tmul x y =>
    rw [← pair_emb, cross_symm_pair, tug_tmul, row_emb, tug_tmul, map_smul]
    rw [Rat.cast_smul_eq_qsmul]

omit [CharZero K] in
theorem tug_add {W : Type} [AddCommGroup W] [Module K W]
    (e f : Dual K W) (t : W ⊗[K] W) : tug (e+f) t = tug e t + tug f t := by
  induction t using TensorProduct.inductionOn with
  | tmul => simp [add_smul]
  | add => simp [*, add_add_add_comm]

omit [CharZero K] in
theorem tug_smul {W : Type} [AddCommGroup W] [Module K W]
    (a : K) (e : Dual K W) (t : W ⊗[K] W) : tug (a • e) t = a • tug e t := by
  induction t using TensorProduct.inductionOn with
  | tmul => simp [smul_smul]
  | add => simp [*, smul_add]

variable [FiniteDimensional ℚ V]

theorem extended_inverse (B : V ≃ₗ[ℚ] Dual ℚ V) (x : K ⊗[ℚ] V) :
    tug (extended K B.toLinearMap x)
      ((cross K V V).symm (emb K (coevaluation B))) = x := by
  induction x using induction_emb with
  | emb v =>
    rw [extended_row, tug_cross]
    exact congrArg (emb K) (tug_coevaluation B v)
  | add x y hx hy =>
    rw [map_add, tug_add, hx, hy]
  | smul a x hx =>
    rw [map_smul, tug_smul, hx]

end AbsoluteHodge.Polar
