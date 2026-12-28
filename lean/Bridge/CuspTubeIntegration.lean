module

public import OAI.NumberTheory.Transcendence.Geo.Analytic.DrCmp

/-! Relative pullback of actual periods and recognition of a smooth
relative class in an ambient open tube by testing on smooth simplices.
No de Rham comparison on the singular central member is required. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.Disk.Shore.Compact
open OAI.NumberTheory.Transcendence Analytic Form Betti
open TopologicalSpace (MetrizableSpace)
set_option maxHeartbeats 2200000
variable {X D Y E : Type} [TopologicalSpace X] [Plots X] [TopologicalSpace D] [Plots D]
    [TopologicalSpace Y] [Plots Y] [TopologicalSpace E] [Plots E]
    {i : ℤ} {u : C(D,X)} {v : C(E,Y)} {hu : ∀ x, SmoothAt u x}
    {hv : ∀ x, SmoothAt v x} {f : C(X,Y)} {g : C(D,E)}
    {α : Form Y} {β : Form E} {y : relCohom ℂ v i}

theorem pull_integral_cochain (hf : ∀ x, SmoothAt f x) {c : (cochain ℂ Y).E i}
    (h : (restrictSmooth ℂ Y).f i c = integralCochain i α) :
    (restrictSmooth ℂ X).f i ((Betti.pull ℂ f).f i c) =
      integralCochain i (pullGlobal f hf α) := by
  have e := congrArg (fun a => a.f i c) (restrictSmooth_pull ℂ f hf)
  exact e.trans ((congrArg ((smoothPull ℂ f hf).f i) h).trans (smoothPull_integralCochain f hf i α))

theorem pull_relative_integral (hu : ∀ x, SmoothAt u x)
    (hf : ∀ x, SmoothAt f x) (hg : ∀ x, SmoothAt g x)
    (w : f.comp u = v.comp g) (ca : d α = 0) (cb : pullGlobal v hv α = d β)
    (h : (relRestrictSmooth ℂ v hv).H i y = relIntegralClass v hv i α β) :
    (relRestrictSmooth ℂ u hu).H i (relPullH ℂ u v f g w i y) =
      relIntegralClass u hu i (pullGlobal f hf α) (pullGlobal g hg β) := by
  obtain ⟨c,hc,rfl,e,e'⟩ := exists_relIntegral_rep ca cb h
  rw [relPullH_apply,Cx.Hom.H_cl _ hc,Cx.Hom.H_cl _ (hc.map _),relIntegralClass]
  apply congrArg (relSmoothCochain ℂ u hu).cl
  exact Cx.fiber.ext (pull_integral_cochain hf e) (pull_integral_cochain hg e')

theorem pull_fiber_integral (hf : ∀ x, SmoothAt f x)
    (ca : d α = 0) (cb : pullGlobal v hv α = d β)
    (h : (relRestrictSmooth ℂ v hv).H i y = relIntegralClass v hv i α β) :
    (restrictSmooth ℂ X).H i (pullH ℂ f i (πH ℂ v i y)) =
      integralClass i (pullGlobal f hf α) := by
  obtain ⟨c,hc,rfl,e,_⟩ := exists_relIntegral_rep ca cb h
  rw [πH_apply,pullH_apply,Cx.Hom.H_cl _ hc,Cx.Hom.H_cl _ (hc.map _),
    Cx.Hom.H_cl _ ((hc.map _).map _),integralClass]
  exact congrArg (smoothCochain ℂ X).cl (pull_integral_cochain hf e)

theorem tube_integration [CManifold X] [MetrizableSpace X] [CManifold D] [MetrizableSpace D]
    [CManifold Y] [MetrizableSpace Y] [CManifold E] [MetrizableSpace E]
    (hf : ∀ x, SmoothAt f x) (hg : ∀ x, SmoothAt g x)
    (w : f.comp u = v.comp g) (ca : d α = 0) (cb : pullGlobal v hv α = 0)
    {x : relCohom ℂ u i}
    (h : (relRestrictSmooth ℂ u hu).H i x = relIntegralClass u hu i (pullGlobal f hf α) 0) :
    ∃ y : relCohom ℂ v i, relPullH ℂ u v f g w i y = x ∧
      ∀ {Z : Type} [TopologicalSpace Z] [Plots Z] (b : C(Z,Y)) (hb : ∀ z, SmoothAt b z),
        (restrictSmooth ℂ Z).H i (pullH ℂ b i (πH ℂ v i y)) =
          integralClass i (pullGlobal b hb α) := by
  obtain ⟨q,hq⟩ := (qiso_relRestrictSmooth ℂ v hv i).surjective
    (relIntegralClass v hv i α 0)
  have e : pullGlobal v hv α = d (0 : Form E) := cb.trans (map_zero _).symm
  refine ⟨q,(qiso_relRestrictSmooth ℂ u hu i).injective ?_,
    fun {_} _ _ _ hb => pull_fiber_integral hb ca e hq⟩
  rw [pull_relative_integral hu hf hg w ca e hq,map_zero,h]

#print axioms tube_integration
end AbsoluteHodge.Bridge.Disk.Shore.Compact
