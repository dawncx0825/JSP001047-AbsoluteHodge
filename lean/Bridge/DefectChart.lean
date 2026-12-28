module
public import Bridge.DefectAway
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Sch.AffineSpace

/-! Coordinates on a marked étale chart over a principal affine open. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.Disk
open OAI.NumberTheory.BirchSwinnertonDyer BSD Common Plate Sing Topology Filter
open OAI.NumberTheory.Transcendence PeriodBounds.MarkedSystems PeriodBounds.ReturnBounds
open scoped BSD.Common.Analytic

variable {σ : Type} {Z : Hall}

def hallSpec (Z : Hall) : Z.Pt ≃ₜ
    (Sch.spec (algebraMap Z.E Z.A)).pt (algebraMap Z.E ℂ) where
  toFun y := ⟨y.toRingHom,RingHom.ext y.commutes⟩
  invFun y := ⟨y.1, RingHom.congr_fun y.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := Sch.continuous_spec_iff.mpr fun r => Sol.continuous_apply r
  continuous_invFun := (Sol.continuous_iff _).mpr fun r => Sch.continuous_spec r

open MvPolynomial in
def coordsHomeo {k : Type} [Field k] (s : k →+* ℂ) : (σ → ℂ) ≃ₜ
    (Sch.spec (algebraMap k (MvPolynomial σ k))).pt s where
  toEquiv := Sch.AffineSpace.equiv s
  continuous_toFun := by
    apply Sch.continuous_spec_iff.mpr
    intro P
    change Continuous fun x : σ → ℂ => eval₂Hom s x P
    induction P using MvPolynomial.induction_on with
    | C a => simp; exact continuous_const
    | add _ _ h h' => simp only [map_add]; exact h.add h'
    | mul_X _ i h => simp only [map_mul,eval₂Hom_X']; exact h.mul (continuous_apply i)
  continuous_invFun := continuous_pi fun i => Sch.continuous_spec (X i)

theorem localCoordinates_etale (Q : MvPolynomial σ Z.E)
    [Algebra (Localization.Away Q) Z.A] [IsScalarTower Z.E (Localization.Away Q) Z.A]
    [Algebra.Etale (Localization.Away Q) Z.A] :
    IsLocalHomeomorph (localCoordinates (Z := Z) Q) := by
  let M := MvPolynomial σ Z.E
  let U := Localization.Away Q
  let d := (algebraMap U Z.A).comp (algebraMap M U)
  have hd : d.Etale := RingHom.Etale.stableUnderComposition _ _
    (RingHom.etale_algebraMap.mpr (Algebra.Etale.of_isLocalizationAway Q))
    (RingHom.etale_algebraMap.mpr inferInstance)
  have e : d.comp (algebraMap Z.E M) = algebraMap Z.E Z.A := by
    rw [IsScalarTower.algebraMap_eq Z.E U Z.A,IsScalarTower.algebraMap_eq Z.E M U]
    rfl
  let u := Sch.specMap d e
  have : AlgebraicGeometry.Etale u.scheme.left := (Sch.etale_specMap_iff e).mpr hd
  exact ((coordsHomeo (σ := σ) (algebraMap Z.E ℂ)).symm.isLocalHomeomorph.comp
    (u.isLocalHomeomorph_app _)).comp
    ((hallSpec Z).isLocalHomeomorph.comp Z.covering.isLocalHomeomorph)

theorem nearby_segments {B : Type} [TopologicalSpace B] [Fintype σ] {f : B → σ → ℂ}
    (hf : IsLocalHomeomorph f) (x : B) :
    ∀ᶠ y in 𝓝 x, ∃ a : unitInterval → B, Continuous a ∧ a 0 = x ∧ a 1 = y ∧
      ∀ t : unitInterval, f (a t) = (1-t.val) • f x + t.val • f y := by
  obtain ⟨e,hx,he⟩ := hf x
  subst f
  obtain ⟨r,hr,hs⟩ := Metric.isOpen_iff.mp e.open_target _ (e.map_source hx)
  filter_upwards [e.open_source.mem_nhds hx,
    e.continuousAt hx (Metric.ball_mem_nhds _ hr)] with y hy hy'
  let s : unitInterval → σ → ℂ := fun t => (1-t.val) • e x + t.val • e y
  have h : Continuous s := by unfold s; fun_prop
  have ht (t : unitInterval) : s t ∈ e.target :=
    hs (convex_ball (e x) r (Metric.mem_ball_self hr) hy'
      (sub_nonneg.mpr t.property.2) t.property.1 (sub_add_cancel _ _))
  refine ⟨e.symm ∘ s,e.continuousOn_symm.comp_continuous h ht,?_,?_,fun t => e.right_inv (ht t)⟩
  · simp [s,e.left_inv hx]
  · simp [s,e.left_inv hy]

end AbsoluteHodge.Bridge.Disk
