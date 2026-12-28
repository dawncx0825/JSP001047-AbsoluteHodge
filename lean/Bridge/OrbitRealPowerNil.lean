module
public import Bridge.OrbitRealPowerMatch

/-! Unipotence of rational inertia can be tested after changing the marked basis, or after a Tate twist. -/
@[expose] public noncomputable section
set_option maxHeartbeats 780000
namespace AbsoluteHodge.Bridge.Disk.Layers.Front
open AlgebraicGeometry CategoryTheory Limits Metric Set Filter Topology Matrix
open OAI.NumberTheory.Transcendence MumfordTate.M Betti Cell Curves Cultivation Ambient
open PeriodBounds PeriodBounds.MarkedSystems PeriodBounds.GeometricFamilies Projection Puiseux

variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

theorem nil_intertwine {A : Matrix I I ℚ} {B : Matrix J J ℚ}
    (L : (I → ℚ) ≃ₗ[ℚ] (J → ℚ)) (m : ∀ v, L (A *ᵥ v) = B *ᵥ L v)
    (h : IsNilpotent (A - 1)) : IsNilpotent (B - 1) := by
  have step (k : ℕ) (v) : L ((A-1)^k *ᵥ v) = (B-1)^k *ᵥ L v := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ',pow_succ',← mulVec_mulVec,← mulVec_mulVec,sub_mulVec,sub_mulVec,
        one_mulVec,one_mulVec,map_sub,m,ih]
  obtain ⟨k,hk⟩ := h
  refine ⟨k,Matrix.ext_of_mulVec_single (fun i => ?_)⟩
  obtain ⟨v,e⟩ := L.surjective (Pi.single i 1)
  rw [← e,← step,hk,zero_mulVec,zero_mulVec,map_zero]

theorem nil_rat (A : GL I ℚ) (r : ℕ) :
    IsNilpotent ((A^r).val - 1) ↔ IsNilpotent (A.val.map (algebraMap ℚ ℂ)^r - 1) := by
  let f := (algebraMap ℚ ℂ).mapMatrix (m := I)
  have hf : Function.Injective f := Matrix.map_injective (algebraMap ℚ ℂ).injective
  rw [← IsNilpotent.map_iff hf,Units.val_pow_eq_pow_val,map_sub,map_pow,map_one]
  rfl

def unitCopy (I : Type) : (I → ℚ) ≃ₗ[ℚ] (I × Unit → ℚ) where
  toFun v j := v j.1
  invFun v j := v (j,())
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem unit_mon {W : Hall} {C : Cage W} (T : C.TangentialMarking)
    {p : ℕ} [Fact p.Prime] (R : HodgeSystem p C.W I) (d : ℤ) (r : ℕ) (v : I → ℚ) :
    unitCopy I (((T.mon R.toArithmeticSystem)^r).val *ᵥ v) =
      ((T.mon (R.tensor (HodgeSystem.tate p C.W d)).toArithmeticSystem)^r).val *ᵥ unitCopy I v := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [pow_succ',pow_succ',Units.val_mul,Units.val_mul,← mulVec_mulVec,← mulVec_mulVec,← ih]
    exact (unit_vec R d _ _ _ _).symm

end AbsoluteHodge.Bridge.Disk.Layers.Front
