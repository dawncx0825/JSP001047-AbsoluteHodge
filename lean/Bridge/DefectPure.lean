module
public import Bridge.DefectMatrix

/-! The actual projective Betti slice, recentered at the middle step, satisfies
the pure polarization inequalities of the analytic disk theorem. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.Disk
open OAI.NumberTheory.BirchSwinnertonDyer BSD Common Plate Sing P6.PoGeo
open scoped Common.Analytic ComplexConjugate ComplexOrder Matrix

variable {R : Type} [CommRing R] (X : QP R) (h : X.Proj) {d : ℕ} (hd : X.Dim d)
    (s : R →+* ℂ) [CompactSpace (X.space.pt s)] (g : Kahler (X.scene s))
    (p : ℤ) {ι : Type} [Fintype ι] (e : (X.B s ℂ).slice (2*p) ≃ₗ[ℂ] (ι → ℂ))
    (he : ∀ x, e (conjugate X s (2*p) x) = star (e x))

include he in
theorem pure_slice (B : Matrix ι ι ℂ) (hB : B.IsHermitian)
    (hL : ∀ x y, x ⬝ᵥ (B *ᵥ y) = frameWeyl X h hd s g p e x y + frameWeyl X h hd s g p e y x) :
    PurePol B (fun j => (cutF X s (2*p) (p+j)).map e.toLinearMap) := by
  refine ⟨hB,?_,?_,?_,?_,?_,?_⟩
  · intro i j le
    exact Submodule.map_mono (cut_anti X s (by omega))
  · refine ⟨-p,eq_top_iff.mpr (fun x _ => (Submodule.mem_map_equiv _).mpr ?_)⟩
    change (e.symm x).val ∈ (X.MH s).F (p + -p)
    rw [add_neg_cancel,(X.MH_bounds s).f_top]
    exact trivial
  · refine ⟨p+1,eq_bot_iff.mpr ?_⟩
    intro x hx
    change x = 0
    apply e.symm.injective
    rw [map_zero]
    exact Subtype.ext ((X.MH_bounds s).f_bot (show 2*p < p + (p+1) by omega)
      (DG.mem_slice.mp (e.symm x).property) ((Submodule.mem_map_equiv _).mp hx))
  · intro j x
    have m := eq_top_iff.mp (opposed X s (2*p) (p+j) h).sup_eq_top
      (Submodule.mem_top (x := e.symm x))
    obtain ⟨a,ha,b,hb,hx⟩ := Submodule.mem_sup.mp m
    refine ⟨e a,⟨a,ha,rfl⟩,(Submodule.mem_map_equiv _).mpr ?_⟩
    rw [symm_star X s p e he,map_sub,LinearEquiv.symm_apply_apply,← hx,add_sub_cancel_left]
    rw [show p + (1-j) = 2*p + 1 - (p+j) by omega]
    exact conjugate_G X _ _ _ hb
  · intro j x y hx hy
    rw [hL]
    have m := (Submodule.mem_map_equiv _).mp hx
    have n := (Submodule.mem_map_equiv _).mp hy
    exact (congrArg₂ (· + ·) (weyl_orth X h hd s g p m n (by omega))
      (weyl_orth X h hd s g p n m (by omega))).trans (zero_add _)
  · intro j x hx hy hn
    have m := (Submodule.mem_map_equiv _).mp hx
    have n : e.symm (star x) ∈ cutF X s (2*p) (p + -j) := (Submodule.mem_map_equiv _).mp hy
    rw [symm_star X s p e he,← sub_eq_add_neg] at n
    have nz : (e.symm x).val ≠ 0 := fun hz => hn (e.symm.injective
      (show e.symm x = e.symm 0 by rw [map_zero]; exact Subtype.ext hz))
    have a : 0 < (-1:ℂ)^j * frameWeyl X h hd s g p e x (star x) := by
      change 0 < (-1:ℂ)^j * weylForm X s p g h hd (e.symm x).val (e.symm (star x)).val
      rw [symm_star X s p e he]
      exact weyl_signed X h hd s g p j _ (DG.mem_slice.mp (e.symm x).property) m n nz
    rw [hL,mul_add]
    refine add_pos ?_ a
    have b : 0 < conj ((-1:ℂ)^j * frameWeyl X h hd s g p e x (star x)) := by
      rw [Complex.pos_iff,Complex.conj_re,Complex.conj_im,zero_eq_neg]
      exact ⟨(Complex.pos_iff.mp a).1,(Complex.pos_iff.mp a).2.symm⟩
    rw [map_mul,map_zpow₀,map_neg,map_one,← frameWeyl_real X h hd s g p e he,star_star] at b
    exact b

end AbsoluteHodge.Bridge.Disk
