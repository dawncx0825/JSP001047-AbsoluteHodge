module
public import Bridge.PolarLine
public import Bridge.OrbitRealCycle
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.Disk
open Matrix OAI.NumberTheory.Transcendence Groups MumfordTate.Spec
open IteratedPeriods PeriodBounds.MarkedSystems
open scoped Kronecker

variable {W : Hall} {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    [Unique J] {p : ℕ} [Fact p.Prime] {V : HodgeSystem p W I} {U : HodgeSystem p W J}

def extendForm (J : Type) [Fintype J] [DecidableEq J] (B : Pairing I) : Pairing (I × J) where
  Q := B.Q ⊗ₖ (1 : Matrix J J ℂ)
  herm := by
    unfold Matrix.IsHermitian
    rw [conjTranspose_kronecker,B.herm.eq,conjTranspose_one]
  isUnit := by
    apply IsUnit.of_mul_eq_one (B.Q⁻¹ ⊗ₖ (1 : Matrix J J ℂ))
    rw [← mul_kronecker_mul,mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp B.isUnit),
      mul_one,one_kronecker_one]
  L := B.L

omit [Unique J] in
theorem extend_rational {B : Pairing I} (h : V.Polar 0 B) :
    IsRationalPoint ℚ (Complex.I ^ (0:ℤ) • (extendForm J B).Q) := by
  obtain ⟨A,ha,_⟩ := rational_polarization h
  rw [zpow_zero,one_smul]
  apply isRationalPoint_matrix_iff_range.mpr
  refine ⟨A ⊗ₖ (1 : Matrix J J ℚ),?_⟩
  ext ⟨i,j⟩ ⟨r,s⟩
  by_cases z : j = s <;> simp [extendForm,← ha,one_apply,z]

theorem line_isometry (b : U.BettiIntegral) (x y : W.Mark) (e : W.loc x = W.loc y) :
    let g := (U.shift x y e).val.map (algebraMap ℚ ℂ)
    gᴴ * g = 1 := by
  obtain ⟨u,hu⟩ := b x y e
  have h := congrArg (fun a : Matrix J J ℤ => a default default) u.val_inv
  simp only [Matrix.mul_apply,Fintype.sum_unique,one_apply_eq] at h
  dsimp only
  rw [← hu]
  ext i j
  rw [show i = default from Subsingleton.elim ..,show j = default from Subsingleton.elim ..]
  let k := (u.val.map (algebraMap ℤ ℚ)).map (algebraMap ℚ ℂ)
  change (kᴴ * k) default default = _
  unfold k
  rcases Int.isUnit_iff.mp (IsUnit.of_mul_eq_one _ h) with hp|hp <;>
    simp [Matrix.mul_apply,hp]

theorem extend_isometry {B : Pairing I} (h : V.Polar 0 B) (b : U.BettiIntegral)
    (x y : W.Mark) (e : W.loc x = W.loc y) :
    (extendForm J B).Isom (((V.tensor U).shift x y e).val.map (algebraMap ℚ ℂ)) := by
  let g := (V.shift x y e).val.map (algebraMap ℚ ℂ)
  let k := (U.shift x y e).val.map (algebraMap ℚ ℂ)
  have eg : ((V.tensor U).shift x y e).val.map (algebraMap ℚ ℂ) = g ⊗ₖ k := by
    change (glTens (V.shift x y e,U.shift x y e)).val.map _ = _
    ext i j
    simp [glTens_val,g,k]
  have ig : gᴴ * B.Q * g = B.Q := h.isom x y e
  have ik : kᴴ * k = 1 := line_isometry b x y e
  rw [eg]
  change (g ⊗ₖ k)ᴴ * (B.Q ⊗ₖ (1 : Matrix J J ℂ)) * (g ⊗ₖ k) = B.Q ⊗ₖ (1 : Matrix J J ℂ)
  rw [conjTranspose_kronecker,← mul_kronecker_mul,← mul_kronecker_mul,mul_one,ig,ik]

end AbsoluteHodge.Bridge.Disk
