module
public import Bridge.OrbitRealShoreSeries

/-! Localizing a convergent disk expansion at the coordinate gives the convergent Laurent expansion at every nonzero parameter. -/
@[expose] public noncomputable section
set_option maxHeartbeats 720000
namespace AbsoluteHodge.Bridge.Disk.Shore
open AlgebraicGeometry CategoryTheory Set Filter Topology Matrix
open OAI.NumberTheory.Transcendence PeriodBounds PeriodBounds.MarkedSystems Puiseux
open CommAlgCat

open LaurentSeries
theorem local_sum {A B : Type} [CommRing A] [CommRing B] [Algebra A B] (t : A)
    [IsLocalization.Away t B] {z : ℂ} (nz : z ≠ 0)
    (g : B →+* ℂ⸨X⸩) (u : B →+* ℂ)
    (h : ∀ a, HasSumAt (g (algebraMap A B a)) z (u (algebraMap A B a)))
    (v : g (algebraMap A B t) = HahnSeries.single 1 1) (b : B) :
    HasSumAt (g b) z (u b) := by
  obtain ⟨n,a,r⟩ := IsLocalization.Away.surj t b
  have wz : u (algebraMap A B t) = z := by
    have y := h t
    rw [v] at y
    simpa using y.unique (HasSumAt.single 1 1)
  have r₁ : g (algebraMap A B a) * HahnSeries.single (-(n:ℤ)) 1 = g b := by
    rw [← r,map_mul,map_pow,v,HahnSeries.single_pow,mul_assoc,HahnSeries.single_mul_single]
    simp
  have r₂ : u (algebraMap A B a) * (1 * z ^ (-(n:ℤ))) = u b := by
    rw [← r,map_mul,map_pow,wz,mul_assoc,_root_.zpow_neg,_root_.zpow_natCast,one_mul,
      mul_inv_cancel₀ (pow_ne_zero _ nz),mul_one]
  rw [← r₁,← r₂]
  exact (h a).mul (HasSumAt.single _ _) nz

theorem variable_single :
    (HahnSeries.ofPowerSeries ℤ ℂ (Polynomial.X : Polynomial ℂ)) = HahnSeries.single 1 1 := by
  apply Represents.unique (r := 1) (f := fun z => z) _ _ one_pos
  · intro z _ _
    simpa using HasSumAt.polynomial (Polynomial.X : Polynomial ℂ) z
  · intro z _ _
    simpa using HasSumAt.single (z := z) 1 1

theorem setting_single {H : Hall} {C : Cage H} (x : H.Mark) (z : ℂ) :
    (C.setting x z).float C.w = HahnSeries.single 1 1 := by
  have ok : C.ArcOK (H.loc x).toRingHom Polynomial.X := by
    intro i _ h
    exact Polynomial.X_ne_C _ h
  exact (C.arc_w _ _ _ ok).trans variable_single

end AbsoluteHodge.Bridge.Disk.Shore
