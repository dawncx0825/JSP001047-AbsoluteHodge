module
public import Bridge.OrbitRealSections
public import OAI.NumberTheory.Transcendence.Deep.ProjectiveLine.Compactification

/-! The additional two disjoint sections 1 and 2 on the projective
line. Both avoid zero and infinity over any rational base. -/
@[expose] public noncomputable section
set_option maxHeartbeats 650000
namespace AbsoluteHodge.Bridge.Disk.Layers
open AlgebraicGeometry CategoryTheory Limits Set Scheme.IdealSheafData
open ProjectiveLine

variable (S : Scheme.{0})

abbrev oneS := ProjectiveLine.mk 0 (𝟙 S) 1
abbrev twoS := ProjectiveLine.mk 0 (𝟙 S) (1+1)

theorem sep : Disjoint (range (oneS S)) (range (twoS S)) := by
  let U := (ProjectiveLine S).basicOpen (ratio S 0 - 1)
  have a : oneS S ⁻¹ᵁ U = ⊥ := by
    let h := lands_mk 0 (𝟙 S) 1
    have e : S.basicOpen ((oneS S).appLE _ _ h (ratio S 0 - 1)) = oneS S ⁻¹ᵁ U := by
      erw [Scheme.basicOpen_appLE, top_inf_eq]
    rw [← e,map_sub,map_one]
    change S.basicOpen (h.coord - 1) = ⊥
    rw [coord_mk,sub_self,Scheme.basicOpen_zero]
  have b : twoS S ⁻¹ᵁ U = ⊤ := by
    let h := lands_mk 0 (𝟙 S) (1+1)
    have e : S.basicOpen ((twoS S).appLE _ _ h (ratio S 0 - 1)) = twoS S ⁻¹ᵁ U := by
      erw [Scheme.basicOpen_appLE, top_inf_eq]
    rw [← e,map_sub,map_one]
    change S.basicOpen (h.coord - 1) = ⊤
    rw [coord_mk,add_sub_cancel_right,Scheme.basicOpen_one]
  rw [disjoint_left]
  rintro _ ⟨x,rfl⟩ ⟨y,hy⟩
  have h : y ∈ twoS S ⁻¹ᵁ U := by rw [b];trivial
  have e : x ∈ oneS S ⁻¹ᵁ U := by
    change oneS S x ∈ U
    rw [← hy]
    exact h
  rw [a] at e
  exact e

theorem outside {x : Γ(S,⊤)} (hu : IsUnit x) (k : Fin 2) :
    ∀ y ∈ range (ProjectiveLine.mk 0 (𝟙 S) x), y ∉ (centerIdeal S k).support := by
  have h := lands_mk 0 (𝟙 S) x
  have h1 : Lands (ProjectiveLine.mk 0 (𝟙 S) x) 1 :=
    (isUnit_coord_iff h (by decide : (0:Fin 2) ≠ 1)).mp (by rw [coord_mk];exact hu)
  rintro _ ⟨z,rfl⟩
  fin_cases k
  · exact (notMem_centerIdeal_iff _ (by decide : (0:Fin 2) ≠ 1)).mpr (h1.mem z)
  · exact (notMem_centerIdeal_iff _ (by decide : (1:Fin 2) ≠ 0)).mpr (h.mem z)

def doubleIdeal : (ProjectiveLine S).IdealSheafData := (oneS S).ker * (twoS S).ker

theorem line_snc (u : S ⟶ Sp ℚ) :
    (π S).SNC (Sum.elim (centerIdeal S) (fun _ : Unit => doubleIdeal S)) := by
  have a : IsUnit ((1:Γ(S,⊤)) + 1) := by
    have h := (isUnit_iff_ne_zero.mpr (by norm_num : (1:ℚ) + 1 ≠ 0)).map
      (u.appTop.hom.comp Sp.global.toRingHom)
    simpa using h
  exact union_snc (sep S) (snc_centerIdeal S) (single_section rdim_π (mk_π ..))
    (single_section rdim_π (mk_π ..))
    (fun y hy k => outside S isUnit_one k y hy)
    (fun y hy k => outside S a k y hy)

end AbsoluteHodge.Bridge.Disk.Layers
