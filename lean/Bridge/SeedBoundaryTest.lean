module
public import Bridge.SeedDualTest
import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.CompatibleClosure

/-! Pass from the central support to the nearby primitive space.
Only the kernel modulo ambient classes is relevant. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.RankTest.Tate
open AlgebraicGeometry CategoryTheory Matrix Filter
open OAI.NumberTheory.Transcendence Groups PeriodBounds MarkedSystems GeometricFamilies Puiseux
open Disk Disk.Shore AbsoluteHodge.Bridge.Affine
set_option maxHeartbeats 2500000
variable {W : Hall} {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

open IteratedPeriods Betti Pencil
attribute [local instance] AnRegular.assembled Poincare.assembled
variable {i : ℤ} (M : AffineCompactification W.A)
    (b : Marking W I (Cell.single M.U) i) (e : i = (M.d : ℤ))
local notation "F" => overMark M W.zero

def specialized (sp : cohom ℚ (F).special i →ₗ[ℚ] (J → ℚ)) :
    Matrix J (I × Unit) ℚ :=
  LinearMap.toMatrix' (sp ∘ₗ Pencil.columns M b e W.zero ∘ₗ
    (LinearEquiv.funCongrLeft ℚ ℚ (Equiv.prodUnique I Unit)).symm.toLinearMap)

omit [Fintype J] [DecidableEq J] in
theorem specialized_injective (sp : cohom ℚ (F).special i →ₗ[ℚ] (J → ℚ))
    (ker : LinearMap.ker sp ≤ LinearMap.range (pullH ℚ (subVal (F).special) i)) :
    Function.Injective (specialized M b e sp).mulVec := by
  change Function.Injective (specialized M b e sp).mulVecLin
  rw [injective_iff_map_eq_zero]
  intro x hx
  let L := (LinearEquiv.funCongrLeft ℚ ℚ (Equiv.prodUnique I Unit)).symm
  have hz : sp (Pencil.columns M b e W.zero (L x)) = 0 := by
    simpa [specialized,L] using hx
  obtain ⟨w,hw⟩ := ker (show Pencil.columns M b e W.zero (L x) ∈ LinearMap.ker sp from hz)
  exact L.injective ((columns_mod_ambient M b e W.zero hw.symm).trans (map_zero L).symm)

def AtBoundary (X : HodgeSystem 2 W (I × Unit)) : Prop :=
  ∃ (D : Hall) (f : Pass D W) (C : Cage D) (T : C.TangentialMarking)
    (K : FI) (V : HodgeSystem 2 C.W K) (z : ℂ)
    (sp : cohom ℚ (F).special i →ₗ[ℚ] (K → ℚ)),
    f.Pointed ∧ Function.Injective D.a ∧
    LinearMap.ker sp ≤ LinearMap.range (pullH ℚ (subVal (F).special) i) ∧
    DualTest (X.pull f) T V D.zero z (specialized M b e sp)

theorem AtBoundary.realize {X : HodgeSystem 2 W (I × Unit)} (h : AtBoundary M b e X)
    (hor : X.Horizontal) :
    ∃ (D : Hall) (f : Pass D W), f.Pointed ∧ (X.pull f).Seeded := by
  obtain ⟨D,f,C,T,K,V,z,sp,pt,gen,ker,d⟩ := h
  have hi : Function.Injective (D.loc D.zero) := by rw [D.loc_zero]; exact gen
  let := HorizontalClosure.holds
  exact ⟨D,f,pt,d.seeded hi (hor.pull f).dual (specialized_injective M b e sp ker)⟩

#print axioms specialized_injective
#print axioms AtBoundary.realize
end AbsoluteHodge.Bridge.RankTest.Tate
