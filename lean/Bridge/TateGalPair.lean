module
public import Bridge.TatePairing
public import Bridge.EtaleTwist
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.GalAlt
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Galois
import OAI.NumberTheory.Transcendence.PeriodSystems.TateCharacter

/-! The exact arithmetic path at the generic mark, on BSD's graded
Betti space. No finite-index restriction on the automorphism. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.RankTest.Tate
open AlgebraicGeometry Matrix
open OAI.NumberTheory.BirchSwinnertonDyer BSD Common Plate
open OAI.NumberTheory.Transcendence Groups MumfordTate Arith.Local PeriodBounds MarkedSystems
set_option maxHeartbeats 2600000
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 300000

variable {W : Hall} {d : ℕ} (Z : QP W.A) (pr : Z.Proj) (hd : Z.Dim d)
local notation "P" => ℚ_[2]


theorem chi_cycl (σ : ℂ ≃+* ℂ) (k : ∀ a, σ (W.loc W.zero a) = W.loc W.zero a) :
    coeff ((W.chi 2 (W.via σ.toRingHom k))⁻¹) =
      ((cycl P (swapGal (RingHom.id ℂ) σ.toRingHom))⁻¹).val := by
  let := PeriodSystems.TateCharacter.Theory.holds
  let τ : ℂ ≃ₐ[ℚ] ℂ := { σ with commutes' := fun x => by simp }
  have cy : cycQ 2 (galCRes σ) = cyclotomicCharacter ℂ 2 σ :=
    cyclotomicCharacter_eq 2 (algebraMap qbar ℂ) _ _ (galCRes_coe σ)
  have eq : cycQ 2 (galCRes σ) =
      BSD.Common.cyc ℚ ⟨2,Fact.out⟩ (swapGal (RingHom.id ℂ) σ.toRingHom) :=
    character_eq (AlgHom.id ℚ ℂ) τ.toAlgHom τ rfl ⟨2,Fact.out⟩
  rw [Hall.chi_via,← cy,eq]
  rfl

include hd in
theorem pd_loop (σ : ℂ ≃+* ℂ) (k : ∀ a, σ (W.loc W.zero a) = W.loc W.zero a)
    (x y : Z.B (W.loc W.zero).toRingHom P) :
    let g := Z.galAt P (W.loc W.zero).toRingHom (RingHom.id ℂ) σ.toRingHom (a := (W.loc W.zero).toRingHom) (b := (W.loc W.zero).toRingHom) rfl (RingHom.ext k)
    Z.pd pr (W.loc W.zero).toRingHom P (g x) (g y) =
      coeff ((W.chi 2 (W.via σ.toRingHom k))⁻¹) ^ d * Z.pd pr (W.loc W.zero).toRingHom P x y := by
  rw [chi_cycl]
  suffices h : ∀ (b : W.A →+* ℂ) (e : σ.toRingHom.comp (W.loc W.zero).toRingHom = b),
      let g := Z.galAt P (W.loc W.zero).toRingHom (RingHom.id ℂ) σ.toRingHom (a := (W.loc W.zero).toRingHom) rfl e
      Z.pd pr b P (g x) (g y) =
        ((cycl P (swapGal (RingHom.id ℂ) σ.toRingHom))⁻¹).val ^ d * Z.pd pr (W.loc W.zero).toRingHom P x y from
    h (W.loc W.zero).toRingHom (RingHom.ext k)
  intro b e
  subst b
  exact Z.pd_gal pr hd (W.loc W.zero).toRingHom (RingHom.id ℂ) σ.toRingHom P x y

variable {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]

include hd in
theorem pd_matrix (X : HodgeSystem 2 W I) (M : HodgeSystem 2 W J)
    (σ : ℂ ≃+* ℂ) (k : ∀ a, σ (W.loc W.zero a) = W.loc W.zero a)
    (x : I → Z.B (W.loc W.zero).toRingHom P) (y : J → Z.B (W.loc W.zero).toRingHom P) (B : Matrix I J ℚ)
    (hB : ∀ i j, Z.pd pr (W.loc W.zero).toRingHom P (x i) (y j) = algebraMap ℚ P (B i j))
    (hx : ∀ i, Z.galAt P (W.loc W.zero).toRingHom (RingHom.id ℂ) σ.toRingHom (a := (W.loc W.zero).toRingHom) (b := (W.loc W.zero).toRingHom) rfl
      (RingHom.ext k) (x i) = ∑ a, (X.tr W.zero W.zero (W.via σ.toRingHom k)).val a i • x a)
    (hy : ∀ j, Z.galAt P (W.loc W.zero).toRingHom (RingHom.id ℂ) σ.toRingHom (a := (W.loc W.zero).toRingHom) (b := (W.loc W.zero).toRingHom) rfl
      (RingHom.ext k) (y j) = ∑ a, (M.tr W.zero W.zero (W.via σ.toRingHom k)).val a j • y a) :
    let r := W.via σ.toRingHom k
    let b := B.map (algebraMap ℚ P)
    (X.tr W.zero W.zero r).valᵀ * b * (M.tr W.zero W.zero r).val =
      (coeff ((W.chi 2 r)⁻¹) ^ d) • b := by
  dsimp only
  ext i j
  have h := pd_loop Z pr hd σ k (x i) (y j)
  dsimp only at h
  rw [hx,hy] at h
  simp only [map_sum,map_smul,LinearMap.sum_apply,LinearMap.smul_apply,smul_eq_mul,hB] at h
  rw [Matrix.mul_assoc]
  simp only [Matrix.mul_apply,transpose_apply,Matrix.map_apply,Matrix.smul_apply,
    smul_eq_mul,Finset.mul_sum,mul_comm,mul_left_comm] at h ⊢
  rw [Finset.sum_comm]
  exact h

#print axioms pd_loop
#print axioms pd_matrix
end AbsoluteHodge.Bridge.RankTest.Tate
