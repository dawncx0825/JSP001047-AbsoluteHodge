module
public import Bridge.SharpBetti
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.Affine.Pencil.Kernel
open AlgebraicGeometry CategoryTheory Limits Filter Set
open OAI.NumberTheory.Transcendence IteratedPeriods
open Scheme.Hom LineBundle Scheme.IdealSheafData
set_option maxHeartbeats 1100000
open PeriodBounds PeriodBounds.MarkedSystems PeriodBounds.GeometricFamilies
open Disk MumfordTate.M Betti Curves Cell Matrix Topology Scheme.pt Polynomial Puiseux

theorem lift_root {r : ℝ} (hr : 0 < r) {n : ℕ} (hn : n ≠ 0)
    {t : ℂ} (nt : t ≠ 0) (ht : ‖t‖ < r^n) :
    ∃ z ∈ sector r, (Puiseux.q z)^n = t := by
  let c := (2:ℂ) * Real.pi * Complex.I
  have cn : c ≠ 0 := by
    unfold c
    exact mul_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
      Complex.I_ne_zero
  let z := Complex.log t / ((n:ℂ)*c)
  have nz : (n:ℂ) ≠ 0 := by exact_mod_cast hn
  have eq : (Puiseux.q z)^n = t := by
    change Complex.exp (c * z) ^ n = _
    rw [← Complex.exp_nat_mul,← mul_assoc]
    exact (congrArg Complex.exp (mul_div_cancel₀ (Complex.log t) (mul_ne_zero nz cn))).trans
      (Complex.exp_log nt)
  refine ⟨z,?_,eq⟩
  change ‖Puiseux.q z‖ < r
  by_contra! h
  rw [← eq,norm_pow] at ht
  exact (not_lt_of_ge (pow_le_pow_left₀ hr.le h n)) ht

#print axioms lift_root
end AbsoluteHodge.Bridge.Affine.Pencil.Kernel
