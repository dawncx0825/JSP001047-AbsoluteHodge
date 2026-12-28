module
public import Bridge.OrbitRealPairs
public import OAI.NumberTheory.Transcendence.Geo.Proj.Segre
import OAI.NumberTheory.Transcendence.Geo.Proj.Projective

/-! Product compactification of a hyperplane complement with the
multiplicative group. Two Segre embeddings make the enlarged boundary
a single hyperplane section. -/
@[expose] public noncomputable section
set_option maxHeartbeats 420000
namespace AbsoluteHodge.Bridge.Disk.Layers
open AlgebraicGeometry CategoryTheory Limits Set ProjectiveLine

variable {S : Scheme.{0}} {ι κ : Type} [Finite ι] [Finite κ]

theorem batch {p : S ⟶ Sp ℚ} {a : S ⟶ PSpace ι} {b : S ⟶ PSpace κ}
    (hi : IsClosedImmersion (prod.lift p (prod.lift a b))) (i : ι) (j : κ) :
    IsClosedImmersion (prod.lift p (prod.lift a b ≫ PSpace.segre ι κ)) ∧
    (prod.lift a b ≫ PSpace.segre ι κ) ⁻¹ᵁ PSpace.chart (i,j) =
      (a ⁻¹ᵁ PSpace.chart i) ⊓ (b ⁻¹ᵁ PSpace.chart j) := by
  constructor
  · have : IsClosedImmersion (prod.map (𝟙 (Sp ℚ)) (PSpace.segre ι κ)) :=
      MorphismProperty.of_isPullback (IsPullback.of_prod_snd_with_id _ _) (by infer_instance)
    simpa using IsClosedImmersion.comp (prod.lift p (prod.lift a b))
      (prod.map (𝟙 _) (PSpace.segre ι κ))
  · rw [Scheme.Hom.comp_preimage,PSpace.segre_preimage_chart,Scheme.Hom.preimage_inf,
      ← Scheme.Hom.comp_preimage,← Scheme.Hom.comp_preimage,prod.lift_fst,prod.lift_snd]

def extendOpen (V : S.Opens) : (ProjectiveLine S).Opens :=
  ((π S) ⁻¹ᵁ V) ⊓ chart S 0 ⊓ chart S 1

set_option backward.isDefEq.respectTransparency.types false in
theorem extend_chart {p : S ⟶ Sp ℚ} {a : S ⟶ PSpace ι}
    (hi : IsClosedImmersion (prod.lift p a)) (i : ι) :
    ∃ (b : ProjectiveLine S ⟶ PSpace ((ι × Fin 2) × Fin 2)),
      IsClosedImmersion (prod.lift (π S ≫ p) b) ∧
        b ⁻¹ᵁ PSpace.chart ((i,0),1) = extendOpen (a ⁻¹ᵁ PSpace.chart i) := by
  let r : ProjectiveLine S ⟶ PSpace (Fin 2) := prod.snd
  have h : IsClosedImmersion (prod.lift (π S ≫ p) (prod.lift (π S ≫ a) r)) := by
    have : IsClosedImmersion (prod.map (prod.lift p a) (𝟙 (PSpace (Fin 2)))) :=
      MorphismProperty.prod_map_mem (@IsClosedImmersion : MorphismProperty Scheme.{0}) hi
        (by infer_instance)
    have e : prod.lift (π S ≫ p) (prod.lift (π S ≫ a) r) =
        prod.map (prod.lift p a) (𝟙 _) ≫
          (Limits.prod.associator (Sp ℚ) (PSpace ι) (PSpace (Fin 2))).hom := by
      simp [π,r]
    rw [e]
    infer_instance
  obtain ⟨h₀,e₀⟩ := batch h i 0
  let b := prod.lift (π S ≫ a) r ≫ PSpace.segre ι (Fin 2)
  have h₁ : IsClosedImmersion (prod.lift (π S ≫ p) (prod.lift b r)) := by
    have : IsClosedImmersion (prod.lift (π S ≫ p) (prod.lift b r) ≫
        prod.map (𝟙 _) prod.fst) := by
      simpa [b] using h₀
    have : IsSeparated (prod.map (𝟙 (Sp ℚ)) (prod.fst : PSpace (ι × Fin 2) ⨯ PSpace (Fin 2) ⟶ _)) :=
      MorphismProperty.prod_map_mem (@IsSeparated : MorphismProperty Scheme.{0}) (by infer_instance) (by infer_instance)
    exact .of_comp _ (prod.map (𝟙 _) prod.fst)
  obtain ⟨h₂,e₂⟩ := batch h₁ (i,0) 1
  refine ⟨_,h₂,e₂.trans ?_⟩
  unfold b
  rw [e₀,Scheme.Hom.comp_preimage]
  rfl

end AbsoluteHodge.Bridge.Disk.Layers
