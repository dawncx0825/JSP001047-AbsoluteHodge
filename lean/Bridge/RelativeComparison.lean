module
public import Bridge.RelativeSpecial
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.Affine.Pencil
open AlgebraicGeometry CategoryTheory Limits Filter Set
open OAI.NumberTheory.Transcendence IteratedPeriods
open Scheme.Hom LineBundle Scheme.IdealSheafData
set_option maxHeartbeats 2000000

open PeriodBounds PeriodBounds.MarkedSystems PeriodBounds.GeometricFamilies Puiseux
open Groups Matrix RankTest.Tate Betti Disk Disk.Shore
attribute [local instance] AnRegular.assembled Poincare.assembled
variable {W : Hall} {M : AffineCompactification W.A} {a : ℕ}
    {I : Type} [Fintype I] [DecidableEq I] {i : ℤ}
    (b : Marking W I (Cell.single M.U) i) (e : i = (M.d : ℤ))
    (A : PencilModel W M a)
local notation "S₀" => overMark M W.zero
local notation "V₀" => A.Q.R.tensor (HodgeSystem.tate 2 A.Q.C.W a)
local notation "U₀" => Fin A.Q.rank × Unit

local notation "D₀" => A.Q.H
local notation "T₀" => A.Q.T
local notation "C₀" => A.Q.C

def LimitChecks {H : Hall} {C : Cage H} {J : Type} [Fintype J] [DecidableEq J]
    (X : HodgeSystem 2 H (I × Unit)) (T : C.TangentialMarking) (V : HodgeSystem 2 C.W J)
    (B : Matrix J (I × Unit) ℚ) : Prop :=
  NegativeLifts (X.dual.fiber H.zero) (T.monC V) (B.map (algebraMap ℚ ℂ)) ∧
  ∀ x, Function.Injective (H.loc x) → ∃ w : ℕ → ℂ, Tendsto (fun k => (w k).im) atTop atTop ∧
    Approaches (X.dual.fiber x) (T.monC V) (T.flag V x) (B.map (algebraMap ℚ ℂ)) w

variable (X : HodgeSystem 2 W (I × Unit))

structure Comparison (sp : Before (i := i) A) (z : ℂ) : Prop where
  good : (C₀).Good (D₀).zero z
  inj : Function.Injective sp
  ambient : ∀ v, Restricted A.Q.arrow A.Q.m (C₀).W.zero v →
    ∃ w, sp (pullH ℚ (subVal (S₀).special) i w) = v
  fixed : ∀ v, ((T₀).mon (V₀).toArithmeticSystem).val *ᵥ sp v = sp v
  ar : ∀ (σ : ℂ ≃+* ℂ) (k : ∀ t, σ ((D₀).loc (D₀).zero t) = (D₀).loc (D₀).zero t)
      (r : (C₀).W.Route ((C₀).W.loc ((T₀).atZ (D₀).zero z)) ((C₀).W.loc ((T₀).atZ (D₀).zero z))),
      Transports ((C₀).setting (D₀).zero z) ((C₀).setting (D₀).zero z) σ.toRingHom r →
      ((V₀).tr ((T₀).atZ (D₀).zero z) ((T₀).atZ (D₀).zero z) r).val *
        (specialized M b e sp).map (algebraMap ℚ ℚ_[2]) =
        (specialized M b e sp).map (algebraMap ℚ ℚ_[2]) *
        ((X.pull A.route).dual.tr (D₀).zero (D₀).zero ((D₀).via σ.toRingHom k)).val
  limit : LimitChecks (X.pull A.route) (T₀) A.B.V (specialized M b e (projectSpecial A sp))

theorem at_boundary (gen : DualSupply A.Q.C A.B.V) {sp : Before (i := i) A} {z : ℂ}
    (cmp : Comparison b e A X sp z) : AtBoundary M b e X := by
  refine ⟨A.Q.H,A.route,A.Q.C,A.Q.T,FI.of (Fin A.B.rank),A.B.V,z,projectSpecial A sp,
    A.pointed,A.Q.faithful,special_kernel A sp cmp.inj cmp.ambient,
    A.Q.one,A.Q.large,A.B.pol,A.B.nil,gen,cmp.good,special_fixed b e A sp cmp.fixed,
    ?_,cmp.limit.1,cmp.limit.2⟩
  intro σ k r h
  rw [special_product,Matrix.map_mul,← Matrix.mul_assoc,A.B.out.ar,
    Matrix.mul_assoc,cmp.ar σ k r h,Matrix.mul_assoc]

#print axioms at_boundary
end AbsoluteHodge.Bridge.Affine.Pencil
