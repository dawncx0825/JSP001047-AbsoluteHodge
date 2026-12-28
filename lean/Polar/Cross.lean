module
public import Polar.Pair
public import Mathlib.LinearAlgebra.PerfectPairing.Basic
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Rzn.Sum

/-! A perfect pairing of complementary degrees gives a self-pairing
on their product. Neither factor needs to be self-dual. -/

@[expose] public section
noncomputable section
namespace AbsoluteHodge.Polar
open OAI.NumberTheory.BirchSwinnertonDyer
open BSD Plate ExtQ Rzn TensorProduct Module Filter
open scoped Topology

variable {V W : Type} [AddCommGroup V] [Module ℚ V] [AddCommGroup W] [Module ℚ W]
  {X : Rzn V} {Y : Rzn W} {l : Filter (GalAbs ℚ)}
  (K : Type) [Field K] [CharZero K]

def extendedCross (B : V →ₗ[ℚ] W →ₗ[ℚ] ℚ) :
    K ⊗[ℚ] V →ₗ[K] Dual K (K ⊗[ℚ] W) :=
  (LinearMap.llcomp K _ _ _ (aug K).toLinearMap) ∘ₗ ext₂ K B

theorem extendedCross_apply (B : V →ₗ[ℚ] W →ₗ[ℚ] ℚ) (x : K ⊗[ℚ] V) (y : K ⊗[ℚ] W) :
    extendedCross K B x y = aug K (ext₂ K B x y) := rfl

variable (hl : 𝓝 1 ≤ l) (B : V →ₗ[ℚ] W →ₗ[ℚ] ℚ) [B.IsPerfPair] (hB : X.Pair Y Rzn.unit B l)

/-- Identify each factor with the dual of the opposite factor. -/
def crossForm : (V × W) ≃ₗ[ℚ] Dual ℚ (V × W) :=
  ((LinearEquiv.prodComm ℚ V W).trans
    ((LinearEquiv.ofBijective B.flip (LinearMap.IsPerfPair.bijective_right B)).prodCongr
      (LinearEquiv.ofBijective B (LinearMap.IsPerfPair.bijective_left B)))).trans
    (dualProdDualEquivDual ℚ V W)

theorem crossForm_apply (u v : V × W) :
    crossForm B u v = B u.1 v.2 + B v.1 u.2 := by
  rw [add_comm]
  rfl

def crossDuality : Duality (X.prod Y) :=
  ofPair hl (crossForm B) (by
    have h := hB.compl₁₂ (X.hom_fst Y) (X.hom_snd Y)
    exact h.flip.add h)

theorem extended_crossDuality (u v : K ⊗[ℚ] (V × W)) :
    extended K (crossDuality hl B hB).form.toLinearMap u v =
      extendedCross K B ((LinearMap.fst ..).baseChange K u) ((LinearMap.snd ..).baseChange K v) +
      extendedCross K B ((LinearMap.fst ..).baseChange K v) ((LinearMap.snd ..).baseChange K u) := by
  change extended K (crossForm B).toLinearMap u v = _
  induction u using induction_emb with
  | add u v hu hv => simp only [map_add, LinearMap.add_apply, hu, hv, add_add_add_comm]
  | smul a u hu => simp only [map_smul, LinearMap.smul_apply, hu, smul_add]
  | emb u =>
    induction v using induction_emb with
    | add v w hv hw => simp only [map_add, LinearMap.add_apply, hv, hw, add_add_add_comm]
    | smul a v hv => simp only [map_smul, LinearMap.smul_apply, hv, smul_add]
    | emb v => simp [extended_apply, extendedCross_apply, crossForm_apply]

theorem bc_fst_inl (x : K ⊗[ℚ] V) :
    (LinearMap.fst ℚ V W).baseChange K ((LinearMap.inl ..).baseChange K x) = x := by
  induction x using induction_emb <;> simp [*]

theorem bc_snd_inl (x : K ⊗[ℚ] V) :
    (LinearMap.snd ℚ V W).baseChange K ((LinearMap.inl ..).baseChange K x) = 0 := by
  induction x using induction_emb <;> simp [*]

theorem bc_fst_inr (y : K ⊗[ℚ] W) :
    (LinearMap.fst ℚ V W).baseChange K ((LinearMap.inr ..).baseChange K y) = 0 := by
  induction y using induction_emb <;> simp [*]

theorem bc_snd_inr (y : K ⊗[ℚ] W) :
    (LinearMap.snd ℚ V W).baseChange K ((LinearMap.inr ..).baseChange K y) = y := by
  induction y using induction_emb <;> simp [*]

theorem extended_crossDuality_inl (x : K ⊗[ℚ] V) (v : K ⊗[ℚ] (V × W)) :
    extended K (crossDuality hl B hB).form.toLinearMap ((LinearMap.inl ..).baseChange K x) v =
      extendedCross K B x ((LinearMap.snd ..).baseChange K v) := by
  rw [extended_crossDuality, bc_fst_inl, bc_snd_inl, map_zero, add_zero]

theorem extended_crossDuality_inr (y : K ⊗[ℚ] W) (v : K ⊗[ℚ] (V × W)) :
    extended K (crossDuality hl B hB).form.toLinearMap ((LinearMap.inr ..).baseChange K y) v =
      extendedCross K B ((LinearMap.fst ..).baseChange K v) y := by
  rw [extended_crossDuality, bc_fst_inr, bc_snd_inr, map_zero, LinearMap.zero_apply, zero_add]

theorem extended_crossDuality_inl_inr (x : K ⊗[ℚ] V) (y : K ⊗[ℚ] W) :
    extended K (crossDuality hl B hB).form.toLinearMap
      ((LinearMap.inl ..).baseChange K x) ((LinearMap.inr ..).baseChange K y) =
        extendedCross K B x y := by
  rw [extended_crossDuality_inl, bc_snd_inr]

theorem extended_crossDuality_inr_inl (y : K ⊗[ℚ] W) (x : K ⊗[ℚ] V) :
    extended K (crossDuality hl B hB).form.toLinearMap
      ((LinearMap.inr ..).baseChange K y) ((LinearMap.inl ..).baseChange K x) =
        extendedCross K B x y := by
  rw [extended_crossDuality_inr, bc_fst_inl]

theorem extended_crossDuality_inl_inl (x x' : K ⊗[ℚ] V) :
    extended K (crossDuality hl B hB).form.toLinearMap
      ((LinearMap.inl ..).baseChange K x) ((LinearMap.inl ..).baseChange K x') = 0 := by
  rw [extended_crossDuality_inl, bc_snd_inl, map_zero]

theorem extended_crossDuality_inr_inr (y y' : K ⊗[ℚ] W) :
    extended K (crossDuality hl B hB).form.toLinearMap
      ((LinearMap.inr ..).baseChange K y) ((LinearMap.inr ..).baseChange K y') = 0 := by
  rw [extended_crossDuality_inr, bc_fst_inr, map_zero, LinearMap.zero_apply]

end AbsoluteHodge.Polar
