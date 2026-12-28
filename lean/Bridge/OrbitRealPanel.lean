module
public import Bridge.OrbitRealDual

/-! Reindex all three realizations in the same way and construct
the marked panel for a single degree. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.Disk
open Matrix OAI.NumberTheory.Transcendence Groups PeriodBounds.MarkedSystems MatrixApprox

variable {W : Hall} {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

omit [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] in
theorem rat_permutation (e : I ≃ J) : IsRationalPoint ℚ (basisMap ℂ e.symm) :=
  isRationalPoint_matrix_iff_range.mpr ⟨basisMap ℚ e.symm,by rw [basisMap_map]⟩

def renumberHodge (X : MHS I) (e : I ≃ J) : MHS J where
  W w := (X.W w).comap (basisMap ℂ e.symm).mulVecLin
  F p := (X.F p).comap (basisMap ℂ e.symm).mulVecLin
  defined_W w := (X.defined_W w).mat_comap (rat_permutation e)
  opposed := by
    simp only [(rat_permutation e).conjSub_comap]
    apply X.opposed.comap_bijective
    refine Function.bijective_iff_has_inverse.mpr ⟨fun y => y ∘ e.symm,?_,?_⟩
    · intro x
      simp [basisMap_mulVec_equiv,Function.comp_def]
    · intro y
      simp [basisMap_mulVec_equiv,Function.comp_def]

omit [DecidableEq I] [DecidableEq J] in
theorem renumber_le (e : I ≃ J) {U V : Submodule ℂ (I → ℂ)}
    {T : Matrix I I ℂ} (h : U.map T.mulVecLin ≤ V) :
    ((U.comap (basisMap ℂ e.symm).mulVecLin).map (reindex e e T).mulVecLin) ≤
      V.comap (basisMap ℂ e.symm).mulVecLin := by
  rintro _ ⟨x,hx,rfl⟩
  rw [Submodule.mem_comap,mulVecLin_apply,mulVecLin_apply,mulVec_mulVec,
    msq_basisMap e.symm e.symm,← reindex_symm,Equiv.symm_apply_apply,← mulVec_mulVec]
  exact h ⟨_,hx,rfl⟩

theorem renumber_hom {U V : MHS I} (e : I ≃ J) {T : Matrix I I ℚ}
    (h : U.IsHom V (T.map (algebraMap ℚ ℂ))) :
    (renumberHodge U e).IsHom (renumberHodge V e)
      ((reindex e e T).map (algebraMap ℚ ℂ)) := by
  have hp : IsRationalPoint ℚ ((reindex e e T).map (algebraMap ℚ ℂ)) :=
    isRationalPoint_matrix_iff_range.mpr ⟨_,rfl⟩
  have ht : (reindex e e T).map (algebraMap ℚ ℂ) =
      reindex e e (T.map (algebraMap ℚ ℂ)) := rfl
  refine ⟨hp,?_,?_⟩
  · intro i
    rw [ht]
    exact renumber_le e (h.map_W i)
  · intro i
    rw [ht]
    exact renumber_le e (h.map_F i)

def renumberPanel (X : Panel 2 W I) (e : I ≃ J) : Panel 2 W J where
  toArithmeticSystem := renumber X.toArithmeticSystem e
  fiber s := renumberHodge (X.fiber s) e
  weight s t := by
    funext i
    change ((X.fiber s).W i).comap _ = ((X.fiber t).W i).comap _
    rw [X.weight s t]
  morph s t h := renumber_hom e (X.morph s t h)
  P s := glReindex e (X.P s)
  P_eq s t h := by
    change glReindex e _ = GeneralLinearGroup.map _ (glReindex e (X.shift s t h)) * _
    rw [X.P_eq s t h,map_mul,map_glReindex]

theorem renumber_F {X : Panel 2 W I} {e : I ≃ J} {s : W.Mark} {i : ℤ} {v : J → ℂ} :
    v ∈ ((renumberPanel X e).fiber s).F i ↔ v ∘ e ∈ (X.fiber s).F i := by
  change v ∈ ((X.fiber s).F i).comap (basisMap ℂ e.symm).mulVecLin ↔ _
  rw [Submodule.mem_comap,mulVecLin_apply,basisMap_mulVec_equiv,Equiv.symm_symm]

def shiftedDual (X : Panel 2 W I) (p : ℤ) : Panel 2 W (Unit ⊕ (I × Unit)) :=
  (Panel.tate 2 W 0).sum (X.tensor (Panel.tate 2 W p)).dual

def rowPanel (X : Panel 2 W I) (p : ℤ) : Panel 2 W (Option I) :=
  renumberPanel (shiftedDual X p) (rowNumbers I)

theorem rowPanel_system (X : Panel 2 W I) (p : ℤ) :
    (rowPanel X p).toArithmeticSystem = rowSystem X.toArithmeticSystem p := rfl

end AbsoluteHodge.Bridge.Disk
