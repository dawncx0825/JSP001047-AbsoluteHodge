module
public import Bridge.ScreenPPRepolar
public import Bridge.BasisAdapt

/-! An integral change of frame preserves the polarized integral variation of weight zero. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.Disk
open Matrix Filter OAI.NumberTheory.Transcendence Groups PeriodBounds.MarkedSystems
open MumfordTate.Spec IteratedPeriods OrbitFrame

variable {n : Type} [DecidableEq n] [Fintype n]
    {p : ℕ} [Fact p.Prime] {W : Hall} {B : Pairing n}
    {V : HodgeSystem p W n} (g : GL n ℚ)
local notation "betti" => GeneralLinearGroup.map (algebraMap ℚ ℂ)
local notation "gl" => GeneralLinearGroup.map (Int.castRingHom ℚ)

lemma reframe_F (V : HodgeSystem p W n) (x : W.Mark) :
    ((reframe V g).fiber x).F = push (betti g)⁻¹.val (V.fiber x).F := by
  ext j v
  change (betti g).val *ᵥ v ∈ (V.fiber x).F j ↔ _
  conv_rhs => rw [← one_mulVec v,← (betti g).inv_val,← mulVec_mulVec]
  exact (mulVec_mem_push_iff (betti g)⁻¹.isUnit).symm

lemma reframe_shift (V : HodgeSystem p W n) (x y : W.Mark) (e : W.loc x = W.loc y) :
    (betti g).val * ((reframe V g).shift x y e).val.map (algebraMap ℚ ℂ) =
      (V.shift x y e).val.map (algebraMap ℚ ℂ) * (betti g).val := by
  change g.val.map (algebraMap ℚ ℂ) * _ = _ * g.val.map (algebraMap ℚ ℂ)
  rw [← Matrix.map_mul,← Matrix.map_mul]
  exact congrArg (fun b : GL n ℚ => b.val.map (algebraMap ℚ ℂ))
      (show g * (rebased V g).shift x y e = V.shift x y e * g by simp [rebased,← mul_assoc])

lemma reframe_polar (h : V.Polar 0 B) : (reframe V g).Polar 0 (pullPairing B (betti g)) := by
  constructor
  · intro x k
    change ((V.fiber x).W k).comap (betti g).val.mulVecLin = _
    rw [h.weight]
    split
    · exact top_unique (fun _ _ => Submodule.mem_top)
    · change LinearMap.ker (betti g).val.mulVecLin = ⊥
      exact LinearMap.ker_eq_bot.mpr (show Function.Injective (betti g).val.mulVecLin from mulVec_injective_of_isUnit (betti g).isUnit)
  · have r := h.rational
    simp only [zpow_zero,one_smul] at r ⊢
    obtain ⟨b,eq⟩ := isRationalPoint_matrix_iff_range.mp r
    have tr : g.valᵀ.map (algebraMap ℚ ℂ) = (betti g).valᴴ := by ext; simp
    refine isRationalPoint_matrix_iff_range.mpr ⟨g.valᵀ * b * g.val,?_⟩
    rw [Matrix.map_mul,Matrix.map_mul,eq,tr]
    rfl
  · intro x y e
    let L := ((reframe V g).shift x y e).val.map (algebraMap ℚ ℂ)
    let R := (V.shift x y e).val.map (algebraMap ℚ ℂ)
    let A := (betti g).val
    have eq : A * L = R * A := reframe_shift g V x y e
    change Lᴴ * (Aᴴ * B.Q * A) * L = Aᴴ * B.Q * A
    rw [mul_assoc, mul_assoc, eq,← mul_assoc,← mul_assoc,← mul_assoc Lᴴ,← conjTranspose_mul,eq,conjTranspose_mul]
    have z : Rᴴ * B.Q * R = B.Q := h.isom x y e
    simp only [mul_assoc] at z ⊢
    rw [← mul_assoc B.Q,← mul_assoc Rᴴ,z]
  · intro x
    rw [reframe_F]
    exact pullPairing_anti _ (h.anti _)

lemma reframe_variation (D : GL n ℤ) (h : V.IntegralVariation 0) :
    (reframe V (gl D)).IntegralVariation 0 :=
  ⟨integral_reframe _ _ h.integral,betti_reframe _ _ h.bettiIntegral,
    h.horizontal.mono (re_mono V _),_,reframe_polar _ h.polar.choose_spec⟩

end AbsoluteHodge.Bridge.Disk
