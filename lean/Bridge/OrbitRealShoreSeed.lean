module
public import Bridge.OrbitRealShoreHidden

/-! Apply a cusp specialization to the actual primitive quotient. The remaining compatibilities refer to the explicit matrix of the Betti specialization. -/
@[expose] public noncomputable section
set_option maxHeartbeats 780000
namespace AbsoluteHodge.Bridge.Disk.Layers.Front
open AlgebraicGeometry CategoryTheory Limits Metric Set Filter Topology Matrix
open OAI.NumberTheory.Transcendence MumfordTate.M Betti Cell Curves Cultivation Ambient
open PeriodBounds PeriodBounds.MarkedSystems PeriodBounds.GeometricFamilies Projection Puiseux

variable [Digit] [Analytic.Connectivity] [AnalyticMoves] [AnRegular]
    {d : ℕ} {F : Front d}
    {O : Tests (F := F.pad) (X := F.X) F.product a₁ a₂ d}
    {H : Hall} {P : O.D.Platform H} {Y : Output O P}
    {N : Nearby.Extension F.special F.pad.r} {T : P.C.TangentialMarking}
    {K : Type} [Fintype K] [DecidableEq K]
    {X : HodgeSystem Digit.val H K} {A : HodgeSystem Digit.val H (Fin Y.det.n)}

namespace CuspMap
variable (S : CuspMap Y N T) (e : (K → ℚ) ≃ₗ[ℚ] subH ℚ F.bdry F.pad.r)

def columns : Matrix (Fin Y.det.n) K ℚ := LinearMap.toMatrix' (S.i.comp e.toLinearMap)

@[simp] theorem columns_apply (v : K → ℚ) : S.columns e *ᵥ v = S.i (e v) := by
  change ((S.columns e).mulVecLin v) = _
  simp [columns]

theorem columns_fixed :
    (T.mon Y.det.V.toArithmeticSystem).val * S.columns e = S.columns e := by
  apply Matrix.ext_of_mulVec_single
  intro i
  rw [← mulVec_mulVec,columns_apply,S.fixed]

theorem seeded (a : P.C.aux = 1) (h : T.Tuning 0 Y.det.V A)
    (ar : ∀ s t r, (A.tr s t r).val * (S.columns e).map (algebraMap ℚ ℚ_[Digit.val]) =
      (S.columns e).map (algebraMap ℚ ℚ_[Digit.val]) * (X.tr s t r).val)
    (morph : ∀ s, (X.fiber s).IsHom (A.fiber s) ((S.columns e).map (algebraMap ℚ ℂ))) :
    (X.dual.tensor (Y.det.T.tensor (HodgeSystem.tate Digit.val H d))).Seeded := by
  have := Y.det.nonzero
  let : Unique (Unit × Unit) := ⟨⟨((),())⟩,fun _ => Subsingleton.elim ..⟩
  let i : X.Map A := ⟨S.columns e,ar,morph⟩
  have mono : i.Mono := by
    intro x y eq
    change S.columns e *ᵥ x = S.columns e *ᵥ y at eq
    rw [columns_apply,columns_apply] at eq
    exact e.injective (S.injective eq)
  exact Shore.seeded a P.large h Y.source.h Y.det.generates (mono.hidden (S.columns_fixed e))

end CuspMap

end AbsoluteHodge.Bridge.Disk.Layers.Front
