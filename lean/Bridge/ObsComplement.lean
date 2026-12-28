module
public import Bridge.ObsPositive
public import Bridge.HodgeHolomorphic
public import OAI.NumberTheory.Transcendence.Geo.Analytic.SCV

/-! Fixing one complement in a varying pair. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.ObsGeom
open Filter Topology Module AbsoluteHodge.Bridge.Disk

variable {A E : Type} [TopologicalSpace A]
    [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    {F G : A → Submodule ℂ E} {z : A}

theorem moving_sup (h : IsCompl (F z) (G z)) (hf : liftsAt F z) :
    ∀ᶠ y in 𝓝 z, F y ⊔ G z = ⊤ := by
  let := FiniteDimensional.complete ℂ E
  obtain ⟨T,ea,ha,ma⟩ := hf.operator _ (Submodule.projection_apply_mem h)
  let B := ((G z).projection (F z) h.symm).toContinuousLinearMap
  let D := fun y => T y + B
  have one : D z = 1 := by
    unfold D B
    rw [ea, ← map_add, Submodule.projection_add_projection_eq_id]
    rfl
  have hd : ContinuousAt D z := ha.add continuousAt_const
  have hu : ∀ᶠ y in 𝓝 z, IsUnit (D y) :=
    hd.eventually (Units.isOpen.eventually_mem (show IsUnit (D z) by rw [one]; exact isUnit_one))
  filter_upwards [hu,ma] with y hy my
  refine eq_top_iff.mpr (fun v _ => ?_)
  let x := Ring.inverse (D y) v
  exact Submodule.mem_sup.mpr ⟨T y x,my x,B x,Submodule.projection_apply_mem h.symm x,
    congrArg (fun l : E →L[ℂ] E => l v) (Ring.mul_inverse_cancel _ hy)⟩

theorem stable_compl (h : ∀ᶠ y in 𝓝 z, IsCompl (F y) (G y))
    (hf : liftsAt F z) (hg : liftsAt G z) :
    ∀ᶠ y in 𝓝 z, IsCompl (F y) (G z) ∧ finrank ℂ (F y) = finrank ℂ (F z) := by
  have hz := h.self_of_nhds
  filter_upwards [h,moving_sup hz hf,moving_sup hz.symm hg] with y hy hu hv
  have a := Submodule.finrank_sup_add_finrank_inf_eq (F y) (G z)
  have b := Submodule.finrank_sup_add_finrank_inf_eq (G y) (F z)
  rw [hu,finrank_top] at a
  rw [hv,finrank_top] at b
  have c := Submodule.finrank_add_eq_of_isCompl hz
  have d := Submodule.finrank_add_eq_of_isCompl hy
  refine ⟨⟨?_,codisjoint_iff.mpr hu⟩,by omega⟩
  rw [disjoint_iff]
  exact Submodule.finrank_eq_zero.mp (by omega)

open Classical in
def project (F G : Submodule ℂ E) : E →L[ℂ] E :=
  if h : IsCompl F G then (F.projection G h).toContinuousLinearMap else 0

theorem project_mem {F G : Submodule ℂ E} (h : IsCompl F G) (x : E) :
    project F G x ∈ F := by
  rw [project,dif_pos h]
  exact Submodule.projection_apply_mem h _

theorem project_eq {F G : Submodule ℂ E} (h : IsCompl F G) {x} (hx : x ∈ F) :
    project F G x = x := by
  rw [project,dif_pos h]
  exact Submodule.projection_apply_left h ⟨_,hx⟩

theorem project_factor {F G : Submodule ℂ E} (h : IsCompl F G)
    (T B : E →L[ℂ] E) (u : IsUnit (T+B)) (ht : ∀ x, T x ∈ F) (hb : ∀ x, B x ∈ G) :
    project F G = T * Ring.inverse (T+B) := by
  ext v
  let x := Ring.inverse (T+B) v
  have e : T x + B x = v :=
    congrArg (fun l : E →L[ℂ] E => l v) (Ring.mul_inverse_cancel _ u)
  change project F G v = T x
  rw [← e,map_add,project_eq h (ht _),project,dif_pos h]
  exact (congrArg (T x + ·) (Submodule.projection_apply_right h ⟨_,hb x⟩)).trans (add_zero _)

end AbsoluteHodge.Bridge.ObsGeom
