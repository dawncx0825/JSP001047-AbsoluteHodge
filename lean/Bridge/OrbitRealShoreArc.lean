module
public import Bridge.OrbitRealShoreRaw

/-! For the actual Betti specialization, arithmetic comparison on the full middle cohomology at one generic point yields compatibility of the primitive specialization over the entire base. -/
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

theorem generic_point : ∃ p : Thin P.C S.ε, Function.Injective (H.loc p.val.1) := by
  obtain ⟨x,hx⟩ := H.dense_loc_injective.nonempty
  obtain ⟨z,hz⟩ := sector_nonempty (lt_min (P.C.r_pos T.cusp (H.loc x)) S.pos)
  exact ⟨⟨(x,z),lt_min_iff.mp hz⟩,hx⟩

theorem arithmetic (h : T.Tuning 0 Y.det.V A)
    (p : Thin P.C S.ε) (hs : Function.Injective (H.loc p.val.1))
    (test : ∀ (σ : ℂ ≃+* ℂ) (k : ∀ a, σ (H.loc p.val.1 a) = H.loc p.val.1 a)
      (b : P.C.W.Route (P.C.W.loc (blade T S.ε p)) (P.C.W.loc (blade T S.ε p))),
      Transports (P.C.setting p.val.1 p.val.2) (P.C.setting p.val.1 p.val.2) σ.toRingHom b →
      (Y.R.tr (blade T S.ε p) (blade T S.ε p) b).val * (S.raw e p).map (algebraMap ℚ ℚ_[Digit.val]) =
      (S.raw e p).map (algebraMap ℚ ℚ_[Digit.val]) * (X.tr p.val.1 p.val.1 (H.via σ.toRingHom k)).val)
    (x y : H.Mark) (r : H.Route (H.loc x) (H.loc y)) :
    (A.tr x y r).val * (S.columns (index e)).map (algebraMap ℚ ℚ_[Digit.val]) =
      (S.columns (index e)).map (algebraMap ℚ ℚ_[Digit.val]) *
      ((X.tensor (HodgeSystem.tate Digit.val H d)).tr x y r).val := by
  rw [S.expanded e p]
  exact Shore.projected_transport (A := A) (R := X) (V := Y.det.V) h.reach hs p.property.1
    Y.det.u (S.raw e p) test x y r

end CuspMap

end AbsoluteHodge.Bridge.Disk.Layers.Front
