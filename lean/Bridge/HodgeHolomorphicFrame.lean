module
public import Bridge.HodgeHolomorphic
public import Bridge.HodgePropagateSecond

/-! Holomorphic equations at an actual projective Betti fiber. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.Disk
open OAI.NumberTheory.BirchSwinnertonDyer BSD Plate Sing Topology Filter
open scoped BSD.Common.Analytic

variable {R : Type} [CommRing R] {U : Set ℂ} {X : QP R} (hX : X.Proj)
  (σ : Param R U) (n p : ℤ) [SimplyConnectedSpace U] (z : U)
  {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  (e : (X.B (σ z) ℂ).slice n ≃ₗ[ℂ] E)

theorem holomorphic_equation_on (hU : IsOpen U) (hv : Varies X σ) (v : E) :
    ∃ f : ℂ → E, AnalyticAt ℂ f (z:ℂ) ∧ ∀ᶠ w : U in 𝓝 z,
      (v ∈ first hX σ n p z e w ↔ f w = 0) := by
  classical
  let lift : ℂ → U := fun t => if ht : t ∈ U then ⟨t,ht⟩ else z
  have hl (w : U) : lift w = w := dite_eq_left w.property
  let F (w : U) := (cutF X (σ w) n p).map (frame hX σ n z e w).toLinearMap
  let G (w : U) := (cutG X (σ w) n (n+1-p)).map (frame hX σ n z e w).toLinearMap
  have hf : HolExtends (F ∘ lift) (z:ℂ) := by
    simp only [HolExtends,Function.comp_apply,hl]
    intro x hx
    obtain ⟨f,a,b,c⟩ := hv _ (parallel hX σ n z e) z p x ((first_eq hX σ n p z e z x).mp hx)
    refine ⟨f,a,b,?_⟩
    rw [← hU.isOpenEmbedding_subtypeVal.map_nhds_eq z,eventually_map]
    simp only [hl]
    exact c.mono (fun w hw => (first_eq hX σ n p z e w _).mpr hw)
  have hg : ContExtends (G ∘ lift) (z:ℂ) := by
    simp only [ContExtends,Function.comp_apply,hl]
    intro x hx
    obtain ⟨f,a,b,c⟩ := second_extend hX σ n (n+1-p) z e hv x hx
    refine ⟨f,a,b.continuousAt,?_⟩
    rw [← hU.isOpenEmbedding_subtypeVal.map_nhds_eq z,eventually_map]
    simp only [hl]
    exact c
  have hc (w : U) : IsCompl (F w) (G w) :=
    Submodule.isCompl_map (frame hX σ n z e w) (opposed X (σ w) n p hX)
  obtain ⟨f,a,b⟩ := holomorphic_equation (Eventually.of_forall fun t => hc (lift t)) hf hg v
  refine ⟨f,a,?_⟩
  rw [← hU.isOpenEmbedding_subtypeVal.map_nhds_eq z,eventually_map] at b
  simp only [hl] at b
  exact b

local notation "T" => hX.woven.threaded σ

theorem holomorphic_flat (hU : IsOpen U) (hv : Varies X σ)
    (s : ∀ w : U, X.B (σ w) ℂ) (hs : ((T).transport ℂ).Flat s) :
    ∃ (E : Type) (_ : NormedAddCommGroup E) (_ : NormedSpace ℂ E)
      (f : ℂ → E), AnalyticAt ℂ f (z:ℂ) ∧ ∀ᶠ w : U in 𝓝 z,
        ((X.B (σ w) ℂ).part n (s w) ∈ (X.MH (σ w)).F p ↔ f w = 0) := by
  have := finite_slice X (σ z) n hX
  let e := (Module.finBasis ℂ ((X.B (σ z) ℂ).slice n)).equivFun
  let L := coord hX σ n z e
  have hl (w : U) : L w (s w) = L z (s z) := by
    let q : Path z w := PathConnectedSpace.somePath z w
    exact (congrArg (L w) (hs (.mk q))).symm.trans (parallel hX σ n z e z w q (s z))
  obtain ⟨f,hf,he⟩ := holomorphic_equation_on hX σ n p z e hU hv (L z (s z))
  refine ⟨_,_,_,f,hf,?_⟩
  filter_upwards [he] with w hw
  rw [← hl w] at hw
  exact (coord_first hX σ n p z e w (s w)).symm.trans hw

end AbsoluteHodge.Bridge.Disk
