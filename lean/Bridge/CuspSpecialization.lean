module
public import Bridge.CuspCentral
public import Bridge.CuspGauge

/-! Assemble the two comparisons on the same geometric injection. -/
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
open scoped Kronecker
variable (S : CuspMap Y N T) (e : (K → ℚ) ≃ₗ[ℚ] subH ℚ F.bdry F.pad.r)

open Shore Groups IteratedPeriods.Monodromy

theorem seeded_of_levels (a : P.C.aux = 1) (h : T.Tuning 0 Y.det.V A)
    (p : Thin P.C S.ε) (hs : Function.Injective (H.loc p.val.1))
    (test : S.CentralComparison e X p)
    (neg : ∀ s, NegativeLifts ((X.tensor (HodgeSystem.tate Digit.val H d)).fiber s)
      (T.monC Y.det.V) ((S.columns (index e)).map (algebraMap ℚ ℂ)))
    (approach : ∀ s, ∃ z : ℕ → ℂ, Tendsto (fun k => (z k).im) atTop atTop ∧
      Approaches ((X.tensor (HodgeSystem.tate Digit.val H d)).fiber s)
        (T.monC Y.det.V) (T.flag Y.det.V s)
        ((S.columns (index e)).map (algebraMap ℚ ℂ)) z) :
    ((X.tensor (HodgeSystem.tate Digit.val H d)).dual.tensor
      (Y.det.T.tensor (HodgeSystem.tate Digit.val H d))).Seeded := by
  refine S.seeded (index e) a h (S.arithmetic_of_central e h p hs test) ?_
  intro s
  have fixed : T.monC Y.det.V * (S.columns (index e)).map (algebraMap ℚ ℂ) =
      (S.columns (index e)).map (algebraMap ℚ ℂ) := by
    rw [Cage.TangentialMarking.monC,← Matrix.map_mul,S.columns_fixed]
  obtain ⟨z,hz,hv⟩ := approach s
  exact hom_of_along (h.limit s) (isRationalPoint_matrix_iff_range.mpr ⟨_,rfl⟩)
    fixed (neg s) hz hv

#print axioms seeded_of_levels
end CuspMap
end AbsoluteHodge.Bridge.Disk.Layers.Front
