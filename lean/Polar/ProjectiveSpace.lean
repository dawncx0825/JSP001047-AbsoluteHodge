module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.QP.Beta
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Fields
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Properties

public noncomputable section
namespace AbsoluteHodge.Polar
open OAI.NumberTheory.BirchSwinnertonDyer.BSD
open Plate Common CategoryTheory

variable {R ι κ : Type} [CommRing R]

variable (R) in
private theorem coord_generated (e : ι ≃ κ) :
    LineBundle.Generated (fun j => PS.coord R (e.symm j)) := by
  intro S _ a x
  apply top_unique
  rw [← PS.generated R ι x]
  refine Submodule.span_mono ?_
  rintro _ ⟨i, rfl⟩
  exact ⟨e i, by simp⟩

section Permutation
variable [Finite ι] [Finite κ]

/-- Relabel the homogeneous coordinates by an equivalence of index types. -/
def psPerm (R : Type) [CommRing R] (e : ι ≃ κ) : QP.ps R ι ⟶ QP.ps R κ :=
  ⟨LineBundle.Generated.toPS (coord_generated R e)⟩

private theorem psPerm_rep (e : ι ≃ κ) {S : Type} [CommRing S] (a : R →+* S)
    (x : PS.Point ι S) :
    PS.Point.Rep ((psPerm R e).hom.app a x) x.line (fun j => x.coord (e.symm j)) :=
  LineBundle.Generated.rep (coord_generated R e) (f := a) x

theorem psPerm_symm (e : ι ≃ κ) :
    psPerm R e ≫ psPerm R e.symm = 𝟙 (QP.ps R ι) := by
  refine QP.hom_ext (Sch.hom_ext fun a x => ?_)
  have hx := psPerm_rep e a x
  have hy := psPerm_rep e.symm a ((psPerm R e).hom.app a x)
  change (psPerm R e.symm).hom.app a ((psPerm R e).hom.app a x) = x
  refine PS.Point.eq_of_equiv _ _ (hy.equiv.trans hx.equiv) ?_
  intro i
  rw [LinearEquiv.trans_apply, hy.equiv_coord, hx.equiv_coord, Equiv.symm_symm,
    Equiv.symm_apply_apply]

/-- Reindexing does not affect the rational Betti dimension bound. -/
theorem ps_slice_thin_of_equiv (r : R →+* ℂ) (k : ℤ) (e : ι ≃ κ)
    (h : ∀ x y : ((QP.ps R κ).B r ℚ).slice k, x ≠ 0 → ∃ c : ℚ, y = c • x)
    (x y : ((QP.ps R ι).B r ℚ).slice k) (hx : x ≠ 0) : ∃ c : ℚ, y = c • x := by
  let f := psPerm R e.symm
  have hinj := ((psPerm R e).B_leftInverse r ℚ f (psPerm_symm e)).injective
  have hne : (f.B r ℚ).slice k x ≠ 0 := by
    intro he
    apply hx
    apply Subtype.ext
    apply hinj
    exact (congrArg Subtype.val he).trans (map_zero _).symm
  obtain ⟨c, hc⟩ := h _ ((f.B r ℚ).slice k y) hne
  refine ⟨c, Subtype.ext (hinj ?_)⟩
  rw [DG.slice_coe_smul, (f.B_linear r ℚ ℚ).map_smul]
  exact congrArg Subtype.val hc

end Permutation

/-- The complex points and their topology are definitionally unchanged by
base extension for projective spaces. The hypothesis only concerns projective
spaces over ℚ, with their standard finite coordinate sets. -/
theorem projective_slice_thin [Fintype ι] (s : ℚ →+* ℂ) (k : ℤ)
    (h : ∀ (n : ℕ) (x y : ((QP.ps ℚ (Fin n)).B s ℚ).slice k),
      x ≠ 0 → ∃ c : ℚ, y = c • x)
    (r : R →+* ℂ) (x y : ((QP.ps R ι).B r ℚ).slice k) (hx : x ≠ 0) :
    ∃ c : ℚ, y = c • x :=
  ps_slice_thin_of_equiv s k (Fintype.equivFin ι) (h _) x y hx

/-- Degree-two case in the format of the homogeneous Betti statement. -/
theorem ps_h2_thin [Fintype ι] (s : ℚ →+* ℂ)
    (h : ∀ (n : ℕ) (x y : (QP.ps ℚ (Fin n)).B s ℚ),
      ((QP.ps ℚ (Fin n)).B s ℚ).Deg 2 x → x ≠ 0 →
      ((QP.ps ℚ (Fin n)).B s ℚ).Deg 2 y → ∃ c : ℚ, y = c • x)
    (b : R →+* Qbar) (x y : ((QP.ps R ι).B (arch b) ℚ).slice 2) (hx : x ≠ 0) :
    ∃ c : ℚ, y = c • x := by
  refine projective_slice_thin s 2 ?_ (arch b) x y hx
  intro n u v hu
  obtain ⟨c, hc⟩ := h n u.val v.val u.property (fun he => hu (Subtype.ext he)) v.property
  exact ⟨c, Subtype.ext hc⟩

end AbsoluteHodge.Polar
