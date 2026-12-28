module
public import Bridge.ObsPure

/-! Parallel transport on an even Betti slice in a fixed initial frame. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.ObsGeom
open OAI.NumberTheory.BirchSwinnertonDyer BSD Common Plate Sing
open OAI.NumberTheory.Transcendence MumfordTate.Spec Curves
open AbsoluteHodge.Bridge.Disk
open scoped Common.Analytic Matrix

variable {R A : Type} [CommRing R] [TopologicalSpace A] {Y : QP R}
    (h : Y.Proj) (s : C(A, R →+* ℂ)) {a x y : A} (n : ℤ)
    {ι : Type} (e : (Y.B (s a) ℂ).slice n ≃ₗ[ℂ] (ι → ℂ))

def move (γ : πpath x y) : (Y.B (s x) ℂ).slice n ≃ₗ[ℂ] (Y.B (s y) ℂ).slice n :=
  let q := γ.push s.continuous
  LinearEquiv.ofBijective
    (show (Y.B (s x) ℂ).slice n →ₗ[ℂ] (Y.B (s y) ℂ).slice n from
      { toFun := (h.woven.motionQ ℂ q).slice n
        map_add' := map_add _
        map_smul' := fun t v => Subtype.ext ((h.woven.universal.motionQ_linear ℂ ℂ q).map_smul t v.val) })
    (((h.woven.motionQ ℂ q).bijective_iff_slice.mp (h.woven.universal.motionQ_bijective ℂ q)) n)

theorem move_trans (γ : πpath a x) (δ : πpath x y) (v) :
    move h s n (γ.trans δ) v = move h s n δ (move h s n γ v) := by
  change ride h ((γ.trans δ).push s.continuous) v = _
  rw [PathQ.push_trans,← ride_trans]
  rfl

theorem move_conj (γ : πpath x y) (v) :
    move h s n γ (conjugate Y (s x) n v) = conjugate Y (s y) n (move h s n γ v) :=
  Subtype.ext (h.woven.universal.motionQ_bCoeff _ _ v.val)

def back (γ : πpath a x) : (Y.B (s x) ℂ).slice n ≃ₗ[ℂ] (ι → ℂ) :=
  (move h s n γ).symm.trans e

theorem back_conj (he : ∀ v, e (conjugate Y (s a) n v) = star (e v))
    (γ : πpath a x) (v) :
    back h s n e γ (conjugate Y (s x) n v) = star (back h s n e γ v) := by
  obtain ⟨w,rfl⟩ := (move h s n γ).surjective v
  rw [← move_conj]
  simp [back,he]

def flags (p : ℤ) (x : A) (γ : πpath a x) : Filtration ι :=
  fun j => (cutF Y (s x) n (p+j)).map (back h s n e γ).toLinearMap

theorem mem_flags (p : ℤ) (γ : πpath a x) (j : ℤ) (v) :
    v ∈ flags h s n e p x γ j ↔ move h s n γ (e.symm v) ∈ cutF Y (s x) n (p+j) :=
  Submodule.mem_map_equiv _

def loop (δ : πpath a a) : (ι → ℂ) ≃ₗ[ℂ] (ι → ℂ) :=
  (e.symm.trans (move h s n δ)).trans e

variable [Fintype ι] [DecidableEq ι]

def mon (δ : πpath a a) : GL ι ℂ where
  val := LinearMap.toMatrix' (loop h s n e δ).toLinearMap
  inv := LinearMap.toMatrix' (loop h s n e δ).symm.toLinearMap
  val_inv := by
    apply Matrix.mulVec_injective
    funext v
    simp [← Matrix.mulVec_mulVec]
  inv_val := by
    apply Matrix.mulVec_injective
    funext v
    simp [← Matrix.mulVec_mulVec]

theorem mon_apply (δ : πpath a a) (v) :
    (mon h s n e δ).val *ᵥ v = e (move h s n δ (e.symm v)) :=
  LinearMap.toMatrix'_mulVec _ _

theorem mon_comp (δ δ' : πpath a a) :
    mon h s n e (δ.trans δ') = mon h s n e δ' * mon h s n e δ := by
  apply Units.ext
  apply Matrix.mulVec_injective
  funext v
  rw [Units.val_mul,← Matrix.mulVec_mulVec,mon_apply,mon_apply,mon_apply,
    LinearEquiv.symm_apply_apply,move_trans]

theorem mon_equiv (p : ℤ) (δ : πpath a a) (x : A) (γ : πpath a x) (j : ℤ) (v) :
    v ∈ flags h s n e p x (δ.trans γ) j ↔
      (mon h s n e δ).val *ᵥ v ∈ flags h s n e p x γ j := by
  rw [mem_flags,mem_flags,mon_apply,LinearEquiv.symm_apply_apply,move_trans]

end AbsoluteHodge.Bridge.ObsGeom
