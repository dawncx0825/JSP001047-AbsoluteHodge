module
public import Bridge.DefectVariation
public import Bridge.DefectLocalDisk
public import Bridge.DefectIsolation

/-! Continuity of the defect on an actual finite étale chart, first for an
equidimensional projective family. -/
@[expose] public noncomputable section
set_option maxHeartbeats 1200000
namespace AbsoluteHodge.Bridge.Disk
open OAI.NumberTheory.BirchSwinnertonDyer BSD Common Plate Sing Topology Filter
open OAI.NumberTheory.Transcendence PeriodBounds.MarkedSystems PeriodBounds.ReturnBounds
open scoped Common.Analytic

variable {W : Hall} {Y : QP W.A} (hY : Y.Proj) {σ : Type} [Fintype σ]
    (Q : MvPolynomial σ W.E)
    [Algebra (Localization.Away Q) W.A] [IsScalarTower W.E (Localization.Away Q) W.A]
    [Module.Finite (Localization.Away Q) W.A] [Algebra.Etale (Localization.Away Q) W.A]
    {d : ℕ} (hd : Y.Dim d) (p : ℤ)

include Q hd in
theorem marked_lifts {ι : Type} [Fintype ι]
    (e : fiber Y (2*p) W.zero ≃ₗ[ℂ] (ι → ℂ))
    (he : ∀ x, e (conjugate Y (markEval W W.zero) (2*p) x) = star (e x))
    (j : ℤ) (x : W.Mark) : liftsAt (markedF hY e j) x := by
  classical
  obtain ⟨B,hB⟩ := pure_mark hY hd p e he
  obtain ⟨r,hr,h⟩ := local_disks (localCoordinates_etale Q) x
  let F := fun t k => markedF hY e (p+k) t
  have hV : ∀ᶠ t in 𝓝 x, ∃ (h0 : 0 ≤ r t) (h1 : r t ≤ 1) (a : diskThree → W.Mark),
      a disk0 = x ∧ a (diskAt _ h0 h1) = t ∧
      P6.PoGeo.Varies (fun z : diskThree => z.val) B (F ∘ a) := by
    filter_upwards [h] with t ht
    obtain ⟨h0,h1,a,v,ha,hx,ht,hf⟩ := ht
    exact ⟨h0,h1,a,hx,ht,marked_varies hY ha p e hB
      (horizontal_chart hY Q Metric.isOpen_ball a ha (localCoordinates Q x) v hf)⟩
  have H := lifts_of_variations (F := F) (hB x) hr hV (j-p)
  change liftsAt (markedF hY e (p+(j-p))) x at H
  rwa [show p+(j-p) = j by omega] at H

include Q hd in
theorem continuous_dim {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (v : fiber Y (2*p) W.zero) (L : fiber Y (2*p) W.zero →ₗ[ℂ] E) :
    Continuous (fun t => L (measured hY v p t)) := by
  have : CompactSpace (Y.space.pt (markEval W W.zero)) :=
    Y.space.compactSpace_pt_of_universallyClosed _
  obtain ⟨ι,hi,e,he⟩ := real_frame Y (markEval W W.zero) (2*p) hY
  have hc : Continuous (fun t => e (measured hY v p t)) := by
    apply continuous_iff_continuousAt.mpr
    intro t
    exact measured_continuousAt hY e p v t (marked_lifts hY Q hd p e he _ _)
      (marked_lifts hY Q hd p e he _ _)
  have h := (L.comp e.symm.toLinearMap).continuous_of_finiteDimensional.comp hc
  simpa only [Function.comp_def,LinearMap.comp_apply,LinearEquiv.coe_coe,
    LinearEquiv.symm_apply_apply] using h

end AbsoluteHodge.Bridge.Disk
