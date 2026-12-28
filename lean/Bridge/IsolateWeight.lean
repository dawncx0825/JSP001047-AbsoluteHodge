module
public import Bridge.IsolateAdapted

/-! Dimension bounds of Zhang–Yang, Lemma 3.2. The image filtration on
the quotient can have positive index sum. No Hodge structure on the
kernel is required. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Isolate
open Module Submodule OAI.NumberTheory.Transcendence MumfordTate.Spec
variable {n : Type} [DecidableEq n] [Fintype n] {q : ℕ}

private theorem conjugate_dim (D : Submodule ℂ (Fin q → ℂ)) :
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

theorem paired_steps {B : Pairing n} {G : Filtration n} (hg : B.Pure G)
    (π : (n → ℂ) →ₗ[ℂ] (Fin q → ℂ)) (hπ : Function.Surjective π)
    (hr : ∀ x, π (star x) = star (π x)) (j : ℤ) :
    q ≤ finrank ℂ ((G j).map π) + finrank ℂ ((G (1-j)).map π) := by
  let A := (G j).map π
  let C := (G (1-j)).map π
  let D := C.comap (starLinearEquiv ℂ).toLinearMap
  have ht : A ⊔ D = ⊤ := by
    apply eq_top_iff.mpr
    intro x _
    obtain ⟨y,rfl⟩ := hπ x
    obtain ⟨a,ha,b,hb,rfl⟩ := Submodule.mem_sup.mp
      ((hg.compl j).sup_eq_top.ge (Submodule.mem_top (x := y)))
    rw [map_add]
    exact Submodule.add_mem_sup ⟨a,ha,rfl⟩ (show star (π b) ∈ C from ⟨star b,hb,hr b⟩)
  have h := Submodule.finrank_sup_add_finrank_inf_eq A D
  rw [ht, finrank_top, finrank_pi, Fintype.card_fin,
    show finrank ℂ D = finrank ℂ C from conjugate_dim C] at h
  exact (Nat.le_add_right _ _).trans_eq h

/-- Index sum by summation by parts, pairing the two opposite steps. -/
def indexSum (N : ℕ) (D : ℤ → Submodule ℂ (Fin q → ℂ)) : ℝ :=
  ∑ i ∈ Finset.range N,
    ((finrank ℂ (D ((i:ℤ)+1)) : ℝ) + finrank ℂ (D (-(i:ℤ))) - q)

theorem index_nonneg {B : Pairing n} {G : Filtration n} (hg : B.Pure G)
    (π : (n → ℂ) →ₗ[ℂ] (Fin q → ℂ)) (hπ : Function.Surjective π)
    (hr : ∀ x, π (star x) = star (π x)) (N : ℕ) :
    0 ≤ indexSum N (fun j => (G j).map π) := by
  apply Finset.sum_nonneg
  intro i _
  apply sub_nonneg.mpr
  have hd := paired_steps hg π hπ hr ((i:ℤ)+1)
  rw [show 1 - ((i:ℤ)+1) = -(i:ℤ) by ring] at hd
  exact_mod_cast hd

omit [DecidableEq n] [Fintype n] in
theorem active_dim (e : (n → ℂ) →ₗ[ℂ] ℂ) (he : e ≠ 0)
    (π : (n → ℂ) →ₗ[ℂ] (Fin q → ℂ)) (hπ : Function.Surjective π)
    (hk : LinearMap.ker π ≤ LinearMap.ker e) :
    (finrank ℂ ((LinearMap.ker e).map π) : ℝ) = (q:ℝ) - 1 := by
  obtain ⟨L,hL⟩ := LinearMap.exists_rightInverse_of_surjective π
    (LinearMap.range_eq_top.mpr hπ)
  have hv (x : n → ℂ) : (e.comp L) (π x) = e x := by
    have hm : L (π x) - x ∈ LinearMap.ker π := by
      rw [LinearMap.mem_ker,map_sub,← LinearMap.comp_apply,hL,LinearMap.id_apply,sub_self]
    exact sub_eq_zero.mp (by rw [LinearMap.comp_apply,← map_sub];exact hk hm)
  have hker : (LinearMap.ker e).map π = LinearMap.ker (e.comp L) := by
    ext x
    obtain ⟨y,rfl⟩ := hπ x
    constructor
    · rintro ⟨z,hz,h⟩
      rw [LinearMap.mem_ker,← h,hv]
      exact hz
    · rw [LinearMap.mem_ker,hv]
      exact fun hy => ⟨y,hy,rfl⟩
  have hne : e.comp L ≠ 0 := by
    intro h
    exact he (LinearMap.ext fun x => (hv x).symm.trans (by rw [h];rfl))
  have hs : (e.comp L).range = ⊤ := by
    apply LinearMap.range_eq_top.mpr
    obtain ⟨x,hx⟩ : ∃ x, (e.comp L) x ≠ 0 := by
      by_contra! hh
      exact hne (LinearMap.ext hh)
    intro z
    exact ⟨(z / (e.comp L) x) • x, by rw [map_smul,smul_eq_mul,div_mul_cancel₀ _ hx]⟩
  have h := (e.comp L).finrank_range_add_finrank_ker
  rw [hs,finrank_top,finrank_self,finrank_pi,Fintype.card_fin] at h
  rw [hker,eq_sub_iff_add_eq,add_comm]
  exact_mod_cast h

end AbsoluteHodge.Isolate
