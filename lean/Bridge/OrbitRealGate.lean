module
public import Bridge.OrbitRealNotes

/-! Transport from a fixed home marking along an embedding, then change
the marking over the target auxiliary point. -/
@[expose] public noncomputable section
set_option maxHeartbeats 600000
namespace AbsoluteHodge.Bridge.Disk
open Matrix Filter Topology
open OAI.NumberTheory.Transcendence PeriodBounds PeriodBounds.MarkedSystems
open PeriodBounds.HodgeBounds PeriodBounds.SchwarzBounds
variable [Digit] {W : Hall} {I : Type} [Fintype I] [DecidableEq I]
    {V : ArithmeticSystem Digit.val W I} {int : V.Integral}
    (fr : ArithmeticSystem.TorsorFrame int) (hi : V.BettiIntegral)

theorem frame_coord (n : ℕ) (s t y : W.Mark) (e : W.loc t = W.loc y)
    (σ : ℂ →+* ℂ) (he : ∀ a, σ (W.loc s a) = W.loc t a)
    (v : I → ℤ) (hv : (V.tr s t (W.via σ he)).val *ᵥ (fun j => (v j : ℚ_[Digit.val])) =
      fun j => (v j : ℚ_[Digit.val]))
    (r : fr.T n →+* ℂ) (g : GL I (DigitRing n))
    (hp : (fr.T n).push g (σ.comp r) = (fr.frame n y).toRingHom) :
    g.val *ᵥ ((frameGauge (fr.T n) (fr.frame n s) r)⁻¹.val *ᵥ (fun j => (v j : DigitRing n))) =
      fun j => ((changeZ hi _ _ e).val.mulVec v j : DigitRing n) := by
  let k := GeneralLinearGroup.map (Int.castRingHom (DigitRing n)) (changeZ hi _ _ e)
  let a := ArithmeticSystem.toDigitRing n (int.trZ s t (W.via σ he))
  have hh : (fr.T n).push g (σ.comp r) =
      (fr.T n).push (k*a) (σ.comp (fr.frame n s).toRingHom) := by
    rw [hp,Torsor.push_mul,transport_frame fr n s t σ he,turn_frame fr hi n t y e]
  have hg := frameGauge_product _ (fr.frame n s) _ r g _ hh
  rw [hg,mulVec_mulVec,← Units.val_mul,mul_inv_cancel_right,Units.val_mul,← mulVec_mulVec,
    guards_mod int n s t _ v hv]
  exact (funext ((Int.castRingHom (DigitRing n)).map_mulVec _ _)).symm

end AbsoluteHodge.Bridge.Disk
