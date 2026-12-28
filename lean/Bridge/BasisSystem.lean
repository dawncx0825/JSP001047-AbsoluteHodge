module
public import Bridge.KernelHodge

/-! Change rational coordinates simultaneously on every marked fiber. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.OrbitFrame
open Matrix Module OAI.NumberTheory.Transcendence Groups PeriodBounds.MarkedSystems

variable {n m : Type} [DecidableEq n] [Fintype n] [DecidableEq m] [Fintype m]
    {p : ℕ} [Fact p.Prime] {H : Hall} (X : HodgeSystem p H n) (g : GL n ℚ)
local notation "base" => GeneralLinearGroup.map (algebraMap ℚ ℚ_[p])
local notation "betti" => GeneralLinearGroup.map (algebraMap ℚ ℂ)

def rebased : ArithmeticSystem p H n where
  tr s t r := (base g)⁻¹ * X.tr s t r * base g
  shift s t e := g⁻¹ * X.shift s t e * g
  continuous_tr s t := (continuous_const.mul (X.continuous_tr s t)).mul continuous_const
  tr_trans s t u r d := by simp [X.tr_trans,mul_assoc]
  tr_sail s t q := by simp [X.tr_sail]
  tr_dock s t e := by simp [X.tr_dock]

theorem whole (M : MHS n) : M.IsSub (betti g).val.mulVecLin.range := by
  rw [LinearMap.range_eq_top.mpr (show Function.Surjective (betti g).val.mulVecLin from
      mulVec_surjective_iff_isUnit.mpr (betti g).isUnit)]
  obtain ⟨a,ha⟩ := M.opposed.topW
  rw [← ha]
  exact M.isSub_W _

def reFiber (s : H.Mark) : MHS n :=
  (X.fiber s).comap (isRationalPoint_matrix_iff_range.mpr ⟨g.val,rfl⟩)
    (mulVec_injective_of_isUnit (betti g).isUnit) (whole g _)

theorem reShift (s t : H.Mark) (e : H.loc s = H.loc t) :
    (reFiber X g s).IsHom (reFiber X g t) (((rebased X g).shift s t e).val.map (algebraMap ℚ ℂ)) := by
  let i := (betti g).val
  let u := ((rebased X g).shift s t e).val.map (algebraMap ℚ ℂ)
  let G := (X.shift s t e).val.map (algebraMap ℚ ℂ)
  have eq : i * u = G * i := by
    change g.val.map (algebraMap ℚ ℂ) * _ = _ * g.val.map (algebraMap ℚ ℂ)
    unfold u G
    rw [← Matrix.map_mul,← Matrix.map_mul]
    exact congrArg (fun b : GL n ℚ => b.val.map (algebraMap ℚ ℂ))
      (show g * (rebased X g).shift s t e = X.shift s t e * g by simp [rebased,← mul_assoc])
  constructor
  · exact isRationalPoint_matrix_iff_range.mpr ⟨_,rfl⟩
  · intro k
    rintro _ ⟨v,hv,rfl⟩
    change i *ᵥ (u *ᵥ v) ∈ (X.fiber t).W k
    rw [mulVec_mulVec,eq,← mulVec_mulVec]
    exact (X.morph s t e).map_W _ ⟨_,hv,rfl⟩
  · intro k
    rintro _ ⟨v,hv,rfl⟩
    change i *ᵥ (u *ᵥ v) ∈ (X.fiber t).F k
    rw [mulVec_mulVec,eq,← mulVec_mulVec]
    exact (X.morph s t e).map_F _ ⟨_,hv,rfl⟩

def reframe : HodgeSystem p H n where
  toArithmeticSystem := rebased X g
  fiber := reFiber X g
  weight s t := by
    funext k
    change ((X.fiber s).W k).comap (betti g).val.mulVecLin =
      ((X.fiber t).W k).comap (betti g).val.mulVecLin
    rw [X.weight s t]
  morph := reShift X g

def backward : (reframe X g).Map X where
  β := g.val
  ar s t r := congrArg Units.val
    (show X.tr s t r * base g = base g * (rebased X g).tr s t r by simp [rebased,← mul_assoc])
  morph s := MHS.comap_isHom (isRationalPoint_matrix_iff_range.mpr ⟨g.val,rfl⟩)
    (mulVec_injective_of_isUnit (betti g).isUnit) (whole g _)

theorem re_mono : (backward X g).Mono := mulVec_injective_of_isUnit g.isUnit
theorem re_epi : (backward X g).Epi := mulVec_surjective_iff_isUnit.mpr g.isUnit

end AbsoluteHodge.Bridge.OrbitFrame
