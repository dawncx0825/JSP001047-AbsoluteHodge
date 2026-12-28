module
public import Bridge.BasisSystem

/-! Invariance of saturated integral sublattices, both arithmetic and Betti. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.OrbitFrame
open Matrix Module OAI.NumberTheory.Transcendence Groups PeriodBounds.MarkedSystems

variable {n m : Type} [DecidableEq n] [Fintype n] [DecidableEq m] [Fintype m]
    {p : ℕ} [Fact p.Prime] {H : Hall} (X : HodgeSystem p H n) (g : GL n ℚ)
local notation "base" => GeneralLinearGroup.map (algebraMap ℚ ℚ_[p])
local notation "betti" => GeneralLinearGroup.map (algebraMap ℚ ℂ)

theorem invariant_block {R E : Type} [CommRing R] [Field E] (φ : R →+* E)
    (hφ : Function.Injective φ) (A : Matrix n m R) (B : Matrix m n R)
    (r : B * A = 1) (M : GL n R) (V : GL m E)
    (sq : M.val.map φ * A.map φ = A.map φ * V.val) :
    ∃ U : GL m R, GeneralLinearGroup.map φ U = V := by
  have back : M⁻¹.val.map φ * A.map φ = A.map φ * V⁻¹.val := by
    calc
      _ = M⁻¹.val.map φ * ((A.map φ * V.val) * V⁻¹.val) := by simp [Matrix.mul_assoc]
      _ = _ := by rw [← sq,← Matrix.mul_assoc,← Matrix.mul_assoc,← Matrix.map_mul]; simp
  have block (D : GL n R) (Z : GL m E) (s : D.val.map φ * A.map φ = A.map φ * Z.val) :
      (B * D.val * A).map φ = Z.val := by
    rw [Matrix.map_mul,Matrix.map_mul,Matrix.mul_assoc,s,← Matrix.mul_assoc,← Matrix.map_mul,r]
    simp
  have h := block M V sq
  have i := block M⁻¹ V⁻¹ back
  refine ⟨⟨B * M.val * A,B * M⁻¹.val * A,?_,?_⟩,Units.ext h⟩
  · apply Matrix.map_injective hφ
    dsimp only
    rw [Matrix.map_mul,h,i]; simp
  · apply Matrix.map_injective hφ
    dsimp only
    rw [Matrix.map_mul,h,i]; simp

variable {X} {Y : HodgeSystem p H m} (f : Y.Map X)
    (A : Matrix n m ℤ) (B : Matrix m n ℤ)
    (r : B * A = 1) (e : f.β = A.map (Int.castRingHom ℚ))
include r e in
theorem inherited (h : X.Integral) : Y.Integral := by
  intro s t u
  obtain ⟨M,hM⟩ := h s t u
  apply invariant_block _ (fun _ _ e => PadicInt.ext e)
    (A.map (Int.castRingHom ℤ_[p])) (B.map (Int.castRingHom ℤ_[p]))
    (by rw [← Matrix.map_mul,r]; simp) M
  have b := f.ar s t u
  rw [← hM,e] at b
  have cast : (A.map (Int.castRingHom ℤ_[p])).map (algebraMap ℤ_[p] ℚ_[p]) =
      (A.map (Int.castRingHom ℚ)).map (algebraMap ℚ ℚ_[p]) := by ext; simp
  rw [cast]
  exact b

include r e in
theorem inherited_betti (h : X.BettiIntegral) : Y.BettiIntegral := by
  intro s t u
  obtain ⟨M,hM⟩ := h s t u
  apply invariant_block _ (by intro a b; simp) A B r M
  have b := Disk.KernelLattice.at_dock f s t u
  rw [← hM,e] at b
  exact b

end AbsoluteHodge.Bridge.OrbitFrame
