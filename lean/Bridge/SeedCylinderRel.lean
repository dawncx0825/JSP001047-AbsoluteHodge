module
public import Bridge.SeedSegreRel
public import OAI.NumberTheory.Transcendence.Geo.Proj.BaseChange

/-! The two horizontal components are zero and infinity. No
connectedness is imposed on the affine source. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.Affine
open AlgebraicGeometry CategoryTheory Limits Filter
open OAI.NumberTheory.Transcendence Spread Spread.Tower IteratedPeriods
set_option maxHeartbeats 2200000
namespace Pencil
open ProjectiveLine SFT Set Disk.Layers
variable {R : Type} [CommRing R] (M : AffineCompactification R)

abbrev ambient := Pencil.extendX M.bar
abbrev interior := M.U.prod (Gm R)
def enter : interior M ⟶ ambient M where
  hom := Pencil.cylinder M.U ≫ ProjectiveLine.map M.j.hom
  «over» := by
    change _ ≫ ProjectiveLine.π M.bar.X ≫ M.bar.π = _
    rw [Category.assoc,map_π_assoc,M.j.over,← Category.assoc,Pencil.cylinder_π]
    exact (SFT.fst M.U (Gm R)).over

instance open_line : IsOpenImmersion (ProjectiveLine.map M.j.hom) :=
  MorphismProperty.of_isPullback (isPullback_map M.j.hom).flip inferInstance

instance enter_open : IsOpenImmersion (enter M).hom := by
  unfold enter
  infer_instance

lemma enter_image : (enter M).hom.opensRange = extendOpen M.j.hom.opensRange := by
  change (Pencil.cylinder M.U ≫ ProjectiveLine.map M.j.hom).opensRange = _
  rw [Scheme.Hom.opensRange_comp,Pencil.cylinder_range]
  have eq : chart M.U.X 0 ⊓ chart M.U.X 1 =
      ProjectiveLine.map M.j.hom ⁻¹ᵁ (chart M.bar.X 0 ⊓ chart M.bar.X 1) := by
    rw [Scheme.Hom.preimage_inf,map_preimage_chart,map_preimage_chart]
  rw [eq,Scheme.Hom.image_preimage_eq_opensRange_inf,open_of_pull (isPullback_map M.j.hom),
    extendOpen,inf_assoc]

theorem chart_full : FullChart (enter M) := by
  obtain ⟨ι,_,a,i,hi,he⟩ := M.hyperplane
  obtain ⟨b,hb,eq⟩ := rel_chart hi i
  have h : a ⁻¹ᵁ PSpace.chart i = M.j.hom.opensRange := TopologicalSpace.Opens.ext (Set.ext he)
  rw [h,← enter_image] at eq
  exact ⟨_,inferInstance,b,((i,0),1),hb,fun x => Iff.of_eq (congrArg (fun V => x ∈ V) eq)⟩

theorem bound (y : ProjectiveLine M.bar.X) :
    (∀ k, y ∉ (centerIdeal M.bar.X k).support) ↔
      y ∈ chart M.bar.X 0 ∧ y ∈ chart M.bar.X 1 := by
  constructor
  · intro h
    exact ⟨(notMem_centerIdeal_iff y (by decide : (1:Fin 2) ≠ 0)).mp (h 1),
      (notMem_centerIdeal_iff y (by decide : (0:Fin 2) ≠ 1)).mp (h 0)⟩
  · intro h k
    fin_cases k
    · exact (notMem_centerIdeal_iff y (by decide : (0:Fin 2) ≠ 1)).mpr h.2
    · exact (notMem_centerIdeal_iff y (by decide : (1:Fin 2) ≠ 0)).mpr h.1


def boundary : M.Label ⊕ Fin 2 → (ambient M).X.IdealSheafData :=
  Sum.elim (fun i => (M.D i).comap (ProjectiveLine.π M.bar.X)) (centerIdeal M.bar.X)

theorem boundary_range (x : (ambient M).X) :
    x ∈ range (enter M).hom ↔ ∀ i, x ∉ (boundary M i).support := by
  change x ∈ (enter M).hom.opensRange ↔ _
  rw [enter_image]
  simp only [boundary,Sum.forall,Sum.elim_inl,Sum.elim_inr,Scheme.IdealSheafData.support_comap]
  rw [bound]
  exact and_assoc.trans (and_congr (M.range _) Iff.rfl)

#print axioms chart_full
#print axioms boundary_range
end Pencil
end AbsoluteHodge.Bridge.Affine
