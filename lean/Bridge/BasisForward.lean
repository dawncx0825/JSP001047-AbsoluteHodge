module
public import Bridge.BasisPresent
public import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.Polarizations.PolarizedVariations

/-! Transport the entire extraction along the ambient change of basis. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.OrbitFrame
open Matrix Module OAI.NumberTheory.Transcendence Groups PeriodBounds.MarkedSystems

variable {n m : Type} [DecidableEq n] [Fintype n] [DecidableEq m] [Fintype m]
    {p : ℕ} [Fact p.Prime] {H : Hall} (X : HodgeSystem p H n) (g : GL n ℚ)
local notation "base" => GeneralLinearGroup.map (algebraMap ℚ ℚ_[p])
local notation "betti" => GeneralLinearGroup.map (algebraMap ℚ ℂ)

open PeriodBounds PeriodBounds.SchwarzBounds PeriodBounds.FlagInterpolation
local notation "rat" => Int.castRingHom ℚ
local notation "gl" => GeneralLinearGroup.map (Int.castRingHom ℚ)

def forward : X.Map (reframe X g) where
  β := g⁻¹.val
  ar s t r := by
    have e : base g⁻¹ = (base g)⁻¹ := map_inv _ g
    exact congrArg Units.val
      (show (rebased X g).tr s t r * base g⁻¹ = base g⁻¹ * X.tr s t r by simp [rebased,mul_assoc])
  morph s := by
    have back (v) :
        (betti g).val *ᵥ (g⁻¹.val.map (algebraMap ℚ ℂ) *ᵥ v) = v := by
      change g.val.map (algebraMap ℚ ℂ) *ᵥ _ = _
      rw [mulVec_mulVec,← Matrix.map_mul]
      simp
    constructor
    · exact isRationalPoint_matrix_iff_range.mpr ⟨_,rfl⟩
    · intro k
      rintro _ ⟨v,hv,rfl⟩
      change (betti g).val *ᵥ (_ *ᵥ v) ∈ (X.fiber s).W k
      rwa [back]
    · intro k
      rintro _ ⟨v,hv,rfl⟩
      change (betti g).val *ᵥ (_ *ᵥ v) ∈ (X.fiber s).F k
      rwa [back]

theorem forward_mono : (forward X g).Mono := mulVec_injective_of_isUnit g⁻¹.isUnit
theorem forward_epi : (forward X g).Epi := mulVec_surjective_iff_isUnit.mpr g⁻¹.isUnit

variable {X} {Y : HodgeSystem p H m} {R : GL n ℚ}
theorem re_hidden (h : Y.Hidden X R) :
    Y.Hidden (reframe X g) (g⁻¹ * R * g) := by
  obtain ⟨u,i,q,⟨⟨Z,f,b,hf,hb,rfl,rfl⟩,S,hs,ht⟩⟩ := h
  refine ⟨u,_,_,⟨Z,(forward X g).comp f,b,(forward_mono X g).comp hf,hb,rfl,rfl⟩,
    S,?_,ht⟩
  change (g⁻¹.val * R.val * g.val) * (g⁻¹.val * f.β) = g⁻¹.val * f.β * S.val
  simp [Matrix.mul_assoc,← Matrix.mul_assoc g.val g⁻¹.val,hs]

end AbsoluteHodge.Bridge.OrbitFrame
