module
public import Bridge.DefectPieces
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Dimension

/-! A rational isolated Hodge class on a smooth projective family over
a marked finite étale chart forces an algebraic point, provided that
the indicated trail sections are invariant on the selected components. -/
@[expose] public noncomputable section
set_option maxHeartbeats 480000
namespace AbsoluteHodge.Bridge.Disk
open OAI.NumberTheory.BirchSwinnertonDyer BSD Common Plate Sing Topology Filter
open OAI.NumberTheory.Transcendence PeriodBounds.MarkedSystems PeriodBounds.ReturnBounds
open scoped Common.Analytic

variable {W : Hall} {Y : QP W.A} (hY : Y.Proj) {σ : Type} [Fintype σ]
    (Q : MvPolynomial σ W.E)
    [Algebra (Localization.Away Q) W.A] [IsScalarTower W.E (Localization.Away Q) W.A]
    [Module.Finite (Localization.Away Q) W.A] [Algebra.Etale (Localization.Away Q) W.A]

include Q in
theorem continuous_chart (p : ℤ) {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (v : fiber Y (2*p) W.zero) (L : fiber Y (2*p) W.zero →ₗ[ℂ] E) :
    Continuous (fun t => L (measured hY v p t)) := by
  classical
  let I := Set.range Y.dimAt
  let : Finite I := Y.dims_finite
  let := Fintype.ofFinite I
  let V := fun i : I => fiber (Y.piece i) (2*p) W.zero
  let f (i : I) := pullFiber (Y.pieceι i) (2*p) W.zero
  let r (i : I) := Module.finrank ℂ (V i)
  have fin (i : I) : Module.Finite ℂ (V i) := by
    have : (Y.piece i).Proj := Y.piece_proj hY i
    have : CompactSpace ((Y.piece i).space.pt (markEval W W.zero)) :=
      (Y.piece i).space.compactSpace_pt_of_universallyClosed _
    exact finite_slice _ _ _ (Y.piece_proj hY i)
  let e (i : I) : V i ≃ₗ[ℂ] (Fin (r i) → ℂ) := (Module.finBasis ℂ (V i)).equivFun
  let F := LinearMap.pi (fun i => (e i).toLinearMap.comp (f i))
  have inj : Function.Injective F := fun x y h =>
    pull_joint (2*p) x y (fun i => (e i).injective (congrFun h i))
  obtain ⟨g,hg⟩ := F.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr inj)
  have hc : Continuous (fun t => F (measured hY v p t)) := by
    apply continuous_pi
    intro i
    change Continuous (fun t => e i (pullFiber (Y.pieceι i) (2*p) W.zero (measured hY v p t)))
    simp_rw [pull_measured hY (Y.piece_proj hY i)]
    exact continuous_dim (Y.piece_proj hY i) Q (Y.piece_dim i) p _ (e i).toLinearMap
  have h := (L.comp g).continuous_of_finiteDimensional.comp hc
  have he (x) : g (F x) = x := DFunLike.congr_fun hg x
  simpa only [Function.comp_def,LinearMap.comp_apply,he] using h

include Q in
theorem isolated_chart {ι : Type} [Fintype ι] {g : ι → W.A} {p : ℕ}
    (v : qFiber Y (2*(p:ℤ)) W.zero) (hg : Generates W g)
    (hv : complexBetti v.val ∈ (Y.MH (markEval W W.zero)).F p)
    (hiso : isolatedQ hY v) (hf : trailFixedQ hY v g) :
    ∀ r : W.A, IsAlgebraic ℚ (W.a r) := by
  have : CompactSpace (Y.space.pt (markEval W W.zero)) :=
    Y.space.compactSpace_pt_of_universallyClosed _
  obtain ⟨ι,hi,e,_⟩ := real_frame Y (markEval W W.zero) (2*(p:ℤ)) hY
  exact isolated_total hY v hg hv hiso hf e (continuous_chart hY Q p _ e.toLinearMap)

end AbsoluteHodge.Bridge.Disk
