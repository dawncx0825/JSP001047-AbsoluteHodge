module
public import Bridge.PolarTensor
public import Bridge.OrbitRealCycle
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.Disk
open Matrix OAI.NumberTheory.Transcendence Groups MumfordTate.Spec
open IteratedPeriods PeriodBounds.MarkedSystems
open scoped Kronecker

variable {W : Hall} {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    [Unique J] {p : ℕ} [Fact p.Prime] {V : HodgeSystem p W I} {U : HodgeSystem p W J}

omit [Unique J] in
theorem map_of_guards {v : I × J → ℤ}
    (a : (V.dual.tensor U).Guards v) (hn : v ≠ 0) : ∃ f : V.Map U, f.β ≠ 0 := by
  let A : Matrix J I ℚ := .of (fun j i => (v (i,j) : ℚ))
  have nz : A ≠ 0 := by
    intro e
    apply hn
    funext ⟨i,j⟩
    simpa [A] using congrArg (fun m : Matrix J I ℚ => m j i) e
  refine ⟨⟨A,?_,?_⟩,nz⟩
  · intro s t r
    symm
    apply (glTens_dual_vec_iff _ _ _ _).mp
    have e : (A.map (algebraMap ℚ ℚ_[p])).vec = fun i => (v i : ℚ_[p]) := by
      funext ⟨i,j⟩;simp [A,vec]
    rw [e]
    exact a.invariant s t r
  · intro s
    apply (MHS.isHom_iff ..).mpr
    refine ⟨isRationalPoint_matrix_iff_range.mpr ⟨A,rfl⟩,?_⟩
    intro t
    apply (glTens_dual_vec_iff _ _ _ _).mp
    have e : (A.map (algebraMap ℚ ℂ)).vec = fun i => (v i : ℂ) := by
      funext ⟨i,j⟩;simp [A,vec]
    rw [e]
    have ht := (MHS.isHodge_iff_action.mp (a.hodge s)).2 t
    change (((V.fiber s).dual.tens (U.fiber s)).action t).val *ᵥ _ = _ at ht
    rw [MHS.tens_action,MHS.dual_action] at ht
    exact ht

theorem nonzero_epi (f : V.Map U) (hf : f.β ≠ 0) : f.Epi := by
  have r : f.β.mulVecLin.range ≠ ⊥ := by
    intro e
    apply hf
    have he := LinearMap.range_eq_bot.mp e
    ext i j
    have a := congrFun (LinearMap.congr_fun he (Pi.single j 1)) i
    simpa [mulVec,dotProduct,Pi.single_apply] using a
  apply (LinearMap.range_eq_top (f := f.β.mulVecLin)).mp
  apply Submodule.eq_top_of_finrank_eq
  apply le_antisymm (Submodule.finrank_le _)
  rw [Module.finrank_pi,Fintype.card_unique]
  exact Submodule.one_le_finrank_iff.mpr r

variable {C : Cage W}

theorem generates_nonzero {A : HodgeSystem p C.W I} [Nonempty I] (g : C.Generates A) :
    ∃ v, (A.pull C.gate).Guards v ∧ v ≠ 0 := by
  by_contra! h
  have ht : (⊤ : Submodule ℚ (I → ℚ)) ≤ ⊥ := by
    apply (g W.zero).ge.trans
    apply Submodule.span_le.mpr
    rintro _ ⟨v,hv,u,_,rfl⟩
    rw [h v hv]
    simp
    exact mulVec_zero _
  exact top_ne_bot (le_bot_iff.mp ht)

end AbsoluteHodge.Bridge.Disk
