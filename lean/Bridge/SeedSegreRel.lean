module
public import Bridge.OrbitRealCylinder
public import Bridge.SeedChart
import OAI.NumberTheory.Transcendence.Geo.Proj.Projective

/-! Relative Segre chart for the compactification of U × Gm.
The structural morphism to the base is retained throughout. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.Affine
open AlgebraicGeometry CategoryTheory Limits Filter
open OAI.NumberTheory.Transcendence Spread Spread.Tower IteratedPeriods
set_option maxHeartbeats 2200000
namespace Pencil
open ProjectiveLine SFT Set Disk.Layers

variable {T : Scheme.{0}} {S : Scheme.{0}} {ι κ : Type} [Finite ι] [Finite κ]

theorem rel_batch {p : S ⟶ T} {a : S ⟶ PSpace ι} {b : S ⟶ PSpace κ}
    (hi : IsClosedImmersion (prod.lift p (prod.lift a b))) (i : ι) (j : κ) :
    IsClosedImmersion (prod.lift p (prod.lift a b ≫ PSpace.segre ι κ)) ∧
    (prod.lift a b ≫ PSpace.segre ι κ) ⁻¹ᵁ PSpace.chart (i,j) =
      (a ⁻¹ᵁ PSpace.chart i) ⊓ (b ⁻¹ᵁ PSpace.chart j) := by
  constructor
  · have : IsClosedImmersion (prod.map (𝟙 (T)) (PSpace.segre ι κ)) :=
      MorphismProperty.of_isPullback (IsPullback.of_prod_snd_with_id _ _) (by infer_instance)
    simpa using IsClosedImmersion.comp (prod.lift p (prod.lift a b))
      (prod.map (𝟙 _) (PSpace.segre ι κ))
  · rw [Scheme.Hom.comp_preimage,PSpace.segre_preimage_chart,Scheme.Hom.preimage_inf,
      ← Scheme.Hom.comp_preimage,← Scheme.Hom.comp_preimage,prod.lift_fst,prod.lift_snd]

set_option backward.isDefEq.respectTransparency.types false in
theorem rel_chart {p : S ⟶ T} {a : S ⟶ PSpace ι}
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
          (Limits.prod.associator (T) (PSpace ι) (PSpace (Fin 2))).hom := by
      simp [ProjectiveLine.π,r]
    rw [e]
    infer_instance
  obtain ⟨h₀,e₀⟩ := rel_batch h i 0
  let b := prod.lift (π S ≫ a) r ≫ PSpace.segre ι (Fin 2)
  have h₁ : IsClosedImmersion (prod.lift (π S ≫ p) (prod.lift b r)) := by
    have : IsClosedImmersion (prod.lift (π S ≫ p) (prod.lift b r) ≫
        prod.map (𝟙 _) prod.fst) := by
      simpa [b] using h₀
    have : IsSeparated (prod.map (𝟙 (T)) (prod.fst : PSpace (ι × Fin 2) ⨯ PSpace (Fin 2) ⟶ _)) :=
      MorphismProperty.prod_map_mem (@IsSeparated : MorphismProperty Scheme.{0}) (by infer_instance) (by infer_instance)
    exact .of_comp _ (prod.map (𝟙 _) prod.fst)
  obtain ⟨h₂,e₂⟩ := rel_batch h₁ (i,0) 1
  refine ⟨_,h₂,e₂.trans ?_⟩
  unfold b
  rw [e₀,Scheme.Hom.comp_preimage]
  rfl

variable {R : Type} [CommRing R]
abbrev extendX (X : SchFT R) : SchFT R where
  X := ProjectiveLine X.X
  π := π X.X ≫ X.π
  sft := by
    have : IsSFT (π X.X) := inferInstanceAs (IsSFT (PSpace.rel (Fin 2) X.X).π)
    infer_instance

variable (X : SchFT R)

def cylinder : (X.prod (Gm R)).X ⟶ ProjectiveLine X.X :=
  (isPullback_map X.π).lift ((snd _ _).hom ≫ Gm.j R) (fst _ _).hom
    (by rw [Category.assoc,Gm.j_π,(prod_pb X (Gm R)).w])

@[reassoc (attr := simp)] lemma cylinder_π :
    cylinder X ≫ π X.X = (fst X (Gm R)).hom :=
  (isPullback_map X.π).lift_snd ..

lemma cylinder_pb :
    IsPullback (cylinder X) (snd X (Gm R)).hom (ProjectiveLine.map X.π) (Gm.j R) := by
  refine IsPullback.of_right ?_ ((isPullback_map X.π).lift_fst ..) (isPullback_map X.π).flip
  rw [cylinder_π,Gm.j_π]
  exact prod_pb X (Gm R)

instance open_cylinder : IsOpenImmersion (cylinder X) :=
  MorphismProperty.of_isPullback (cylinder_pb X).flip inferInstance

lemma cylinder_range :
    (cylinder X).opensRange = chart X.X 0 ⊓ chart X.X 1 := by
  rw [open_of_pull (cylinder_pb X),Gm.opensRange_j,Scheme.Hom.preimage_inf,
    map_preimage_chart,map_preimage_chart]


#print axioms rel_chart
#print axioms cylinder_range
end Pencil
end AbsoluteHodge.Bridge.Affine
