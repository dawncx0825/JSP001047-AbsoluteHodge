module
public import Bridge.BasisIntegral
public import Bridge.WeightedResidue
public import OAI.NumberTheory.Transcendence.PeriodBounds.SchwarzBounds.IntegralFlags

/-! Adapt a saturated lattice to the entire weight filtration. -/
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

theorem choose_frame :
    ∃ (D : GL n ℤ) (w : n → ℤ),
      AdaptedWeight ((reframe X (gl D)).fiber H.zero) w := by
  obtain ⟨D,w,h⟩ := LatticeSplittings.adapt (X.fiber H.zero)
  refine ⟨D⁻¹,w,fun i => ?_⟩
  let G := GeneralLinearGroup.map (algebraMap ℤ ℂ) D
  have eq : (betti (gl D⁻¹)).val = G⁻¹.val := by
    unfold G
    rw [← map_inv]
    ext; simp
  change ((X.fiber H.zero).W (-i)).comap (betti (gl D⁻¹)).val.mulVecLin = _
  rw [eq]
  have e : ((X.fiber H.zero).W (-i)).comap G⁻¹.val.mulVecLin =
      ((X.fiber H.zero).W (-i)).map G.val.mulVecLin := by
    ext x
    constructor
    · intro hx
      refine ⟨_,hx,?_⟩
      simp [mulVec_mulVec]
    · rintro ⟨v,hv,rfl⟩
      simpa [Submodule.mem_comap,mulVec_mulVec] using hv
  rw [e]
  ext x
  refine (h (-i) x).trans ?_
  simp only [std,Submodule.mem_pi,Set.mem_setOf_eq,Pi.neg_apply,Pi.bot_apply,Submodule.mem_bot]
  exact forall_congr' fun j => imp_congr_left (by omega)

theorem integral_reframe (D : GL n ℤ) (h : X.Integral) :
    (reframe X (gl D)).Integral :=
  inherited (backward X (gl D)) D.val D⁻¹.val D.inv_val rfl h

theorem betti_reframe (D : GL n ℤ) (h : X.BettiIntegral) :
    (reframe X (gl D)).BettiIntegral :=
  inherited_betti (backward X (gl D)) D.val D⁻¹.val D.inv_val rfl h

end AbsoluteHodge.Bridge.OrbitFrame
