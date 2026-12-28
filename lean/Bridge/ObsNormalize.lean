module
public import Bridge.ObsWeyl
public import Bridge.ObsIntegral

/-! A real matrix whose entries have one common automorphism multiplier
becomes rational after a single positive scaling. This avoids choosing
a normalization of the Fubini–Study class. -/
@[expose] public noncomputable section
set_option maxHeartbeats 650000
namespace AbsoluteHodge.Bridge.ObsGeom
open OAI.NumberTheory.BirchSwinnertonDyer BSD Common Plate Sing CategoryTheory
open OAI.NumberTheory.Transcendence Groups MumfordTate.Spec
open Module AbsoluteHodge.Bridge.Disk
open scoped Common.Analytic Matrix

variable {ι : Type} {B : Matrix ι ι ℂ}

theorem positive_scale (hh : B.IsHermitian) (hs : B.IsSymm)
    (h : ∀ τ : ℂ ≃+* ℂ, ∃ c : ℂ, c ≠ 0 ∧ ∀ i j, τ (B i j) = c * B i j) :
    ∃ a : ℝ, 0 < a ∧ IsRationalPoint ℚ ((a:ℂ) • B) := by
  by_cases hz : ∀ i j, B i j = 0
  · refine ⟨1,one_pos,fun τ _ => ?_⟩
    ext i j
    simp [hz]
  push Not at hz
  obtain ⟨i,j,hz⟩ := hz
  have eq : star (B i j) = B i j :=
    (congrFun (congrFun hh.eq j) i).trans (congrFun (congrFun hs.eq i) j)
  have him := congrArg Complex.im eq
  rw [Complex.star_def,Complex.conj_im] at him
  let t := (B i j).re
  have he : (t : ℂ) = B i j := Complex.ext rfl (by simp; linarith)
  have ht : t ≠ 0 := by intro e; apply hz; rw [← he,e,Complex.ofReal_zero]
  refine ⟨|t|⁻¹,inv_pos.mpr (abs_pos.mpr ht),fun τ _ => ?_⟩
  obtain ⟨c,hc,hτ⟩ := h τ
  have ha : τ (|t|:ℝ) = c * (|t|:ℝ) := by
    rcases le_total 0 t with hp | hp
    · rw [abs_of_nonneg hp,he,hτ]
    · rw [abs_of_nonpos hp,Complex.ofReal_neg,map_neg,he,hτ,mul_neg]
  ext k l
  rw [twist_matrix_apply,twist_complex,Matrix.smul_apply,smul_eq_mul,
    Complex.ofReal_inv,map_mul,map_inv₀,ha,hτ]
  rw [mul_inv_rev,← mul_assoc, mul_assoc _ c⁻¹ c,inv_mul_cancel₀ hc,mul_one]

variable {R : Type} [CommRing R] {I : Type} [Fintype I] {Y : QP R}
    (h : Y.Proj) {d : ℕ} (hd : Y.Dim d) (i : Y ⟶ QP.ps R I) [Mono i.hom]
    (s : R →+* ℂ) [CompactSpace (Y.space.pt s)] (p : ℤ)
    [Fintype ι] [DecidableEq ι] (b : Basis ι ℚ ((Y.B s ℚ).slice (2*p)))

theorem rational_scale (hB : B.IsHermitian) (hL : ∀ x y, x ⬝ᵥ (B *ᵥ y) =
      frameWeyl Y h hd s (i.hom.fs _) p (coords Y s _ b) x y +
      frameWeyl Y h hd s (i.hom.fs _) p (coords Y s _ b) y x) :
    ∃ a : ℝ, 0 < a ∧ IsRationalPoint ℚ ((a:ℂ) • B) := by
  apply positive_scale hB (symm_of (fun x y => by rw [hL,hL,add_comm]))
  intro τ
  obtain ⟨c,hc,hτ⟩ := weyl_scale h hd i s τ p (2*p)
  let v (k : ι) := scalarBetti (T := Y) (b k)
  let e := coords Y s _ b
  have he (k) : e.symm (Pi.single k 1) = v k :=
    e.injective ((e.apply_symm_apply _).trans (coords_basis Y s _ b k).symm)
  have hb (k) : bCoeff (Y.pt s) τ.toRingHom.toAddMonoidHom (v k).val = (v k).val := by
    have eq : τ.toRingHom.toAddMonoidHom.comp (algebraMap ℚ ℂ).toAddMonoidHom =
        (algebraMap ℚ ℂ).toAddMonoidHom := congrArg RingHom.toAddMonoidHom
          (Subsingleton.elim (τ.toRingHom.comp (algebraMap ℚ ℂ)) _)
    change bCoeff _ _ (bCoeff _ (algebraMap ℚ ℂ).toAddMonoidHom (b k).val) = _
    rw [bCoeff_bCoeff,eq]
    rfl
  let L (k l : ι) := weylForm Y s p (i.hom.fs _) h hd (v k).val (v l).val
  have hm (k l) : B k l = L k l + L l k := by
    have a := hL (Pi.single k 1) (Pi.single l 1)
    simp only [Matrix.mulVec_single_one, single_dotProduct,one_mul,Matrix.col_apply] at a
    refine a.trans ?_
    change weylForm _ _ _ _ _ _ (e.symm _).val (e.symm _).val +
      weylForm _ _ _ _ _ _ (e.symm _).val (e.symm _).val = _
    rw [he,he]
  have hl (k l) : τ (L k l) = c * L k l := by
    unfold L
    rw [hτ _ _ (DG.mem_slice.mp (v l).property),hb,hb]
  exact ⟨c,hc,fun k l => by rw [hm,map_add,hl,hl,mul_add]⟩

end AbsoluteHodge.Bridge.ObsGeom
