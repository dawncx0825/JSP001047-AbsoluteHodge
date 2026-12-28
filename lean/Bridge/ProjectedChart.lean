module
public import Bridge.ProjectedDefect
public import Bridge.OrbitRealLocal
public import Bridge.ObsFrames

/-! The enlarged base need only furnish invariant sections on the
indicated components. Compactness and isolation are used downstairs. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.Disk
open OAI.NumberTheory.BirchSwinnertonDyer BSD Common Plate Sing Topology Filter
open OAI.NumberTheory.Transcendence PeriodBounds.MarkedSystems PeriodBounds.GeometricFamilies
open scoped BSD.Common.Analytic
set_option maxHeartbeats 800000

def FrameFixed : Prop :=
  ∀ (V : Hall) (Y : QP V.A) (hY : Y.Proj) (d : ℕ), Y.Dim d →
    ∀ (p : ℕ), HasFrame Y (2*(p:ℤ)) → ∀ (v : qFiber Y (2*(p:ℤ)) V.zero),
    complexBetti v.val ∈ (Y.MH (markEval V V.zero)).F p →
    ∃ (W : Hall) (F : Pass W V), F.Pointed ∧ fixedAbove hY v F

variable {V : Hall} {Y : QP V.A} (hY : Y.Proj) {d : ℕ} (hd : Y.Dim d)
    {σ : Type} [Fintype σ] (Q : MvPolynomial σ V.E)
    [Algebra (Localization.Away Q) V.A] [IsScalarTower V.E (Localization.Away Q) V.A]
    [Module.Finite (Localization.Away Q) V.A] [Algebra.Etale (Localization.Away Q) V.A]

include Q hd in
theorem isolated_above (fix : FrameFixed) {p : ℕ} (fr : HasFrame Y (2*(p:ℤ)))
    (v : qFiber Y (2*(p:ℤ)) V.zero) (hv : complexBetti v.val ∈ (Y.MH (markEval V V.zero)).F p)
    (hi : isolatedQ hY v) : ∀ r : V.A, IsAlgebraic ℚ (V.a r) := by
  have : CompactSpace (Y.space.pt (markEval V V.zero)) :=
    Y.space.compactSpace_pt_of_universallyClosed _
  obtain ⟨ι,_,e,_⟩ := real_frame Y (markEval V V.zero) (2*(p:ℤ)) hY
  obtain ⟨W,F,hF,hf⟩ := fix V Y hY d hd p fr v hv
  exact algebraic_above hY v F hF hv hi hf e (continuous_chart hY Q p _ e.toLinearMap)

variable {n : ℕ} {f : Parameters n} {Z : QP (Localization.Away f)} (h : Z.Proj)

include Q in
set_option backward.isDefEq.respectTransparency false in
theorem selected_algebraic (fix : FrameFixed) (ρ : Localization.Away f →+* V.A)
    (hZ : Z.Dim d) (s : Localization.Away f →+* ℂ) {J : Finset (Fin n)}
    (e : Selected f s J V ρ) (p : ℕ) (fr : HasFrame (Z.bc ρ) (2*(p:ℤ)))
    (v : (Z.B s ℚ).slice (2*(p:ℤ))) (hv : complexBetti v.val ∈ (Z.MH s).F p)
    (hr : ringRigid h s J p v) : ∀ i, pointCoords f s i ∈ Set.range (algebraMap qbar ℂ) := by
  have hz := projected_zero ρ e
  subst s
  have ht := isolated_above (h.bc ρ) (hZ.bc ρ) Q fix fr v hv (isolated_selected h ρ e p v hr)
  intro i
  rw [← e.1]
  exact ⟨⟨_,mem_algebraicClosure_iff.mpr (ht (ρ (algebraMap _ (Localization.Away f)
    (MvPolynomial.X i))))⟩,rfl⟩

end AbsoluteHodge.Bridge.Disk

