module
public import Bridge.RelativeCriterion
public import Bridge.OrbitRealArcField

/-! Clear the common denominator of a loop-capturing rational curve
without changing the prescribed first jet or the value at one. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.Affine.Pencil
open AlgebraicGeometry CategoryTheory Limits Filter Set
open OAI.NumberTheory.Transcendence IteratedPeriods
open Scheme.Hom LineBundle Scheme.IdealSheafData
set_option maxHeartbeats 2000000

open PeriodBounds.MarkedSystems Polynomial Disk Disk.Arc MumfordTate.M Curves
variable {R : Type} [CommRing R] [Algebra ℚ R] {ι : Type} [Fintype ι]

theorem coprime_at (q : ℚ[X]) (x : ℚ) (hx : q.eval x ≠ 0) :
    IsCoprime q (X - C x) := by
  obtain ⟨s,hs⟩ := dvd_iff_isRoot.mpr (show (q - C (q.eval x)).IsRoot x by
    simp [IsRoot])
  refine ⟨C (q.eval x)⁻¹,-C (q.eval x)⁻¹ * s,?_⟩
  calc
    _ = C (q.eval x)⁻¹ * (q - (X - C x) * s) := by ring
    _ = 1 := by rw [← hs,sub_sub_cancel,← map_mul,inv_mul_cancel₀ hx,map_one]

omit [Fintype ι] in
theorem normalizer (b : Bubble ι) (k : ℕ) (hz : regular b k 0) (ho : regular b k 1) :
    ∃ r t : ℚ[X], r * scaled k b.Q = 1 + X^2 * (X-1) * t := by
  have aux (x : ℚ) (h : regular b k (algebraMap ℚ ℂ x)) : (scaled k b.Q).eval x ≠ 0 := by
    intro eq
    apply h
    have e := aeval_algebraMap_apply (R := ℚ) ℂ x (scaled k b.Q)
    rw [coe_aeval_eq_eval,eq,map_zero] at e
    simpa [scaled,aeval_comp,zoom,map_ofNat] using e
  have l : IsCoprime (scaled k b.Q) X := by
    simpa using coprime_at _ 0 (aux 0 (by rwa [map_zero]))
  have u : IsCoprime (scaled k b.Q) (X-1) := by
    simpa using coprime_at _ 1 (aux 1 (by rwa [map_one]))
  obtain ⟨r,t,e⟩ := (l.pow_right (n := 2)).mul_right u
  exact ⟨r,-t,by linear_combination e⟩

#print axioms normalizer
end AbsoluteHodge.Bridge.Affine.Pencil
