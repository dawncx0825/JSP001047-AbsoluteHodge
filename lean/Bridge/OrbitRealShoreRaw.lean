module
public import Bridge.OrbitRealShoreTate

/-! Factor the actual specialization matrix through untwisted full cohomology at any marked point close enough to the cusp. -/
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

def index (e : (K → ℚ) ≃ₗ[ℚ] subH ℚ F.bdry F.pad.r) :
    (K × Unit → ℚ) ≃ₗ[ℚ] subH ℚ F.bdry F.pad.r :=
  (LinearEquiv.funCongrLeft ℚ ℚ (Equiv.prodUnique K Unit)).symm.trans e

def raw (p : Thin P.C S.ε) : Matrix (Fin Y.rank) K ℚ :=
  LinearMap.toMatrix' (markedVec Y (S.near p) ∘ₗ F.central ℚ F.pad.r ∘ₗ e.toLinearMap)

theorem raw_apply (p : Thin P.C S.ε) (x : K → ℚ) :
    S.raw e p *ᵥ x = markedVec Y (S.near p) (F.central ℚ F.pad.r (e x)) := by
  change ((S.raw e p).mulVecLin x) = _
  simp [raw]

theorem expanded (p : Thin P.C S.ε) :
    S.columns (index e) = Y.det.u.β * (S.raw e p ⊗ₖ (1 : Matrix Unit Unit ℚ)) := by
  apply Matrix.ext_of_mulVec_single
  intro k
  rw [columns_apply, ← S.reads p, ← mulVec_mulVec]
  unfold markedPrimitive
  simp only [LinearMap.comp_apply,Matrix.mulVecLin_apply]
  apply congrArg (Y.det.u.β.mulVec)
  generalize (Pi.single k 1 : K × Unit → ℚ) = v
  change (fun i : Fin Y.rank × Unit =>
    markedVec Y (S.near p) (F.central ℚ F.pad.r (e (fun a => v (a,())))) i.1) = _
  rw [← raw_apply]
  funext ⟨i,j⟩
  simp [Matrix.mulVec,dotProduct,Fintype.sum_prod_type]

end CuspMap

end AbsoluteHodge.Bridge.Disk.Layers.Front
