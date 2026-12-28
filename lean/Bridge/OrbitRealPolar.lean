module
public import OAI.NumberTheory.Transcendence.MumfordTate.Spec.VDefs
public import OAI.NumberTheory.Transcendence.Groups.RSys.RectField

/-! Duality preserves the real weight-zero polarization at the anchor.
No arithmetic invariance of the chosen pairing is needed here. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.Disk
open Matrix Module OAI.NumberTheory.Transcendence Groups MumfordTate.Spec

variable {I : Type} [Fintype I] [DecidableEq I] {B : Pairing I} {F : Filtration I}

def inversePairing (B : Pairing I) : Pairing I :=
  ⟨B.Q⁻¹,B.herm.inv,isUnit_nonsing_inv_iff.mpr B.isUnit,B.L⟩

omit [Fintype I] [DecidableEq I] in
private theorem conjugate_dim (D : Submodule ℂ (I → ℂ)) :
    finrank ℂ (D.comap (starLinearEquiv ℂ).toLinearMap) = finrank ℂ D := by
  let W := D.comap (starLinearEquiv ℂ).toLinearMap
  let T : W ≃ₗ[ℝ] D :=
    { toFun := fun x => ⟨star x.val,x.property⟩
      invFun := fun x => ⟨star x.val, show star (star x.val) ∈ D by
        rw [star_star];exact x.property⟩
      left_inv := fun x => Subtype.ext (star_star _)
      right_inv := fun x => Subtype.ext (star_star _)
      map_add' := fun x y => Subtype.ext (star_add _ _)
      map_smul' := fun z x => Subtype.ext (by simp) }
  have h := T.finrank_eq
  rw [← Module.finrank_mul_finrank ℝ ℂ W,← Module.finrank_mul_finrank ℝ ℂ D,
    Complex.finrank_real_complex] at h
  change finrank ℂ W = finrank ℂ D
  omega

theorem inverse_steps (h : B.Pure F) (j : ℤ) :
    dotPerp (F (1-j)) = (F j).map B.Q.mulVecLin := by
  symm
  apply Submodule.eq_of_le_of_finrank_eq
  · rintro _ ⟨v,hv,rfl⟩
    apply mem_dotPerp.mpr
    intro x hx
    have he := h.iso (1-j) x v hx (by rwa [sub_sub_cancel])
    exact (dotProduct_comm ..).trans he
  · have e := Submodule.finrank_add_eq_of_isCompl (h.compl j)
    rw [conjugate_dim,finrank_pi] at e
    have hd := finrank_add_finrank_dotPerp (F (1-j))
    let l := LinearEquiv.ofBijective B.Q.mulVecLin
      ⟨mulVec_injective_of_isUnit B.isUnit,mulVec_surjective_iff_isUnit.mpr B.isUnit⟩
    change finrank ℂ ((F j).map l.toLinearMap) = _
    rw [LinearEquiv.finrank_map_eq]
    omega

theorem dual_step (h : B.Pure F) (j : ℤ) (x : I → ℂ) :
    x ∈ dotPerp (F (1-j)) ↔ B.Q⁻¹ *ᵥ x ∈ F j := by
  rw [inverse_steps h j]
  constructor
  · rintro ⟨z,hz,rfl⟩
    rwa [mulVecLin_apply,mulVec_mulVec,nonsing_inv_mul _ ((isUnit_iff_isUnit_det _).mp B.isUnit),one_mulVec]
  · intro hx
    exact ⟨_,hx,by rw [mulVecLin_apply,mulVec_mulVec,
      mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp B.isUnit),one_mulVec]⟩

theorem dual_pure (h : B.Pure F) :
    (inversePairing B).Pure (fun j => dotPerp (F (1-j))) := by
  let Q := B.Q⁻¹
  have hd := (isUnit_iff_isUnit_det _).mp B.isUnit
  have back (x : I → ℂ) : B.Q *ᵥ (Q *ᵥ x) = x := by
    rw [mulVec_mulVec,mul_nonsing_inv _ hd,one_mulVec]
  have bar (x : I → ℂ) : star (Q *ᵥ x) = Q *ᵥ star x := by
    rw [star_mulVec,B.herm.inv.eq,← mulVec_transpose,h.symm.inv.eq]
  refine ⟨h.symm.inv,?_,?_,?_,?_,?_,?_⟩
  · exact fun _ _ e => dotPerp_anti (h.anti (by omega))
  · change dotPerp (F (1 - -(B.L:ℤ))) = ⊤
    rw [show 1 - -(B.L:ℤ) = B.L + 1 by ring,h.bot,dotPerp_bot]
  · change dotPerp (F (1 - ((B.L:ℤ) + 1))) = ⊥
    rw [show 1 - ((B.L:ℤ) + 1) = -(B.L:ℤ) by ring,h.top,dotPerp_top]
  · intro j
    constructor
    · apply Submodule.disjoint_def.mpr
      intro x hx hy
      have hh : star (Q *ᵥ x) ∈ F (1-j) := (bar x).symm ▸ (dual_step h _ _).mp hy
      have he := Submodule.disjoint_def.mp (h.compl j).disjoint _ ((dual_step h _ _).mp hx) hh
      exact (back x).symm.trans (by rw [he,mulVec_zero])
    · rw [codisjoint_iff,eq_top_iff]
      intro x _
      obtain ⟨u,hu,v,hv,he⟩ := Submodule.mem_sup.mp ((h.compl j).sup_eq_top.ge
        (Submodule.mem_top (x := Q *ᵥ x)))
      refine Submodule.mem_sup.mpr ⟨B.Q *ᵥ u,?_,B.Q *ᵥ v,?_,?_⟩
      · rw [inverse_steps h]; exact ⟨_,hu,rfl⟩
      · change star (B.Q *ᵥ v) ∈ dotPerp _
        rw [inverse_steps h,star_mulVec,B.herm.eq,← mulVec_transpose,h.symm.eq]
        exact ⟨star v,hv,rfl⟩
      · rw [← mulVec_add,he,back]
  · intro j x y hx hy
    exact mem_dotPerp.mp hx _ ((dual_step h _ _).mp hy)
  · intro j x hn hx hy
    have nz : Q *ᵥ x ≠ 0 := fun he => hn ((back x).symm.trans (by rw [he,mulVec_zero]))
    have hp := h.pos j _ nz ((dual_step h _ _).mp hx)
      ((bar x).symm ▸ (dual_step h _ _).mp hy)
    rw [back,star_mulVec,B.herm.inv.eq,← dotProduct_mulVec] at hp
    exact hp

end AbsoluteHodge.Bridge.Disk
