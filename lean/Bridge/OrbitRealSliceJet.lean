module
public import OAI.NumberTheory.Transcendence.Geo.Proj.Bertini
public import OAI.NumberTheory.Transcendence.Geo.Smooth.Closed
public import OAI.NumberTheory.Transcendence.Geo.Proj.Slice

/-! Transversality of a bilinear section at the common base of its
first coefficients. A single unit among the second coefficients is
enough, with no constraint on the derivatives of those coefficients. -/
@[expose] public noncomputable section
set_option maxHeartbeats 650000
namespace AbsoluteHodge.Bridge.Disk.Layers
open AlgebraicGeometry CategoryTheory IsLocalRing Scheme.Hom Scheme.IdealSheafData

variable {S X : Scheme.{0}} {f : X ⟶ S} {x : X} {κ ι : Type}
    [Fintype ι] {D : κ → X.IdealSheafData}
    {T W : ι → X.IdealSheafData} {t w : ι → X.Raw}

theorem bilin_coord {z : κ → X.Os x}
    (h : f.Coord x (Sum.elim z (fun i => t i x)))
    (ht : ∀ i, ¬ IsUnit (t i x)) {i : ι} (hw : IsUnit (w i x)) :
    f.Coord x (Option.elim · ((∑ j, t j * w j) x) z) := by
  classical
  let r := residue (X.Os x)
  refine ⟨h.fpAt,(RingHom.formalCoord_iff_surjective_evalPi h.smoothAt.formal
    h.fpAt.essFiniteType r).mpr fun a => ?_⟩
  obtain ⟨v,hv⟩ := h.formal.surjective_evalPi r (Sum.elim (a ∘ some)
    (fun j => if j = i then a none / r (w i x) else 0))
  refine ⟨v,?_⟩
  funext j
  cases j with
  | some k => exact congrFun hv (.inl k)
  | none =>
    have hz (j) : r (t j x) = 0 := (residue_eq_zero_iff _).mpr (ht j)
    have hd (j) : v (t j x) = if j = i then a none / r (w i x) else 0 :=
      congrFun hv (.inr j)
    change v ((∑ j, t j * w j) x) = _
    simp only [Finset.sum_apply,Pi.mul_apply,map_sum,RingHom.Tangent.leibniz,
      hz,zero_mul,zero_add,hd,mul_ite,mul_zero,Finset.sum_ite_eq',Finset.mem_univ,ite_true]
    rw [mul_div_cancel₀ _ (hw.map r).ne_zero]

theorem at_base (sn : f.SNC (Sum.elim D T))
    (ht : ∀ i, (T i).stalk x = Ideal.span {t i x})
    (zt : ∀ i, ¬ IsUnit (t i x)) (hw : ∃ i, IsUnit (w i x)) :
    f.SliceAt x D ((∑ j, t j * w j) x) := by
  have hd : f.SNC D := sn.restrict (e := Sum.inl) Sum.inl_injective
  obtain ⟨z,_,hz⟩ := hd.coord x
  obtain ⟨i,hi⟩ := hw
  right
  refine ⟨z,bilin_coord ?_ zt hi,hz⟩
  let e : active x D ⊕ ι → κ ⊕ ι := Sum.map Subtype.val id
  have he : Function.Injective e := Sum.map_injective.mpr ⟨Subtype.val_injective,Function.injective_id⟩
  refine (sn.sncAt x).coord_of_span he ?_ ?_
  · simp only [support_iSup,TopologicalSpace.Closeds.mem_iInf]
    rintro (j|j)
    · exact j.property
    · change x ∈ (T j).support
      rw [mem_support_iff_stalk_ne_top,ht,Ne,Ideal.span_singleton_eq_top]
      exact zt _
  · rw [stalk_iSup,Ideal.span_range_eq_iSup]
    apply iSup_congr
    rintro (j|j)
    · exact hz j
    · exact ht j

theorem unit_on_base (sn : f.SNC (Sum.elim (Sum.elim D T) W))
    (dim : f.rdim x < 2 * Fintype.card ι)
    (ht : ∀ i, (T i).stalk x = Ideal.span {t i x})
    (hw : ∀ i, (W i).stalk x = Ideal.span {w i x})
    (zt : ∀ i, ¬ IsUnit (t i x)) : ∃ i, IsUnit (w i x) := by
  by_contra! zw
  let e : ι ⊕ ι → (κ ⊕ ι) ⊕ ι := Sum.map Sum.inr id
  have he : Function.Injective e := Sum.map_injective.mpr ⟨Sum.inr_injective,Function.injective_id⟩
  have h : x ∈ (⨆ j, Sum.elim (Sum.elim D T) W (e j)).support := by
    simp only [support_iSup,TopologicalSpace.Closeds.mem_iInf]
    rintro (j|j)
    · change x ∈ (T j).support
      rw [mem_support_iff_stalk_ne_top,ht,Ne,Ideal.span_singleton_eq_top]
      exact zt _
    · change x ∈ (W j).support
      rw [mem_support_iff_stalk_ne_top,hw,Ne,Ideal.span_singleton_eq_top]
      exact zw _
  obtain ⟨_,hc,_⟩ := (sn.sncAt x).exists_coord_range he h
  have le := hc.card_le
  rw [Nat.card_sum,Nat.card_eq_fintype_card] at le
  omega

end AbsoluteHodge.Bridge.Disk.Layers
