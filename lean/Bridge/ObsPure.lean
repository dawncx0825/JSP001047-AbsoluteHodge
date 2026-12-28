module
public import Bridge.DefectAlgebraic
public import OAI.NumberTheory.Transcendence.MumfordTate.Spec.IDefs

/-! Transport the pure polarized slice to the real weight-zero flags used
in the marked CDK theorem. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.ObsGeom
open OAI.NumberTheory.BirchSwinnertonDyer BSD Common Plate P6.PoGeo
open OAI.NumberTheory.Transcendence MumfordTate.Spec
open scoped Common.Analytic Matrix ComplexOrder
open AbsoluteHodge.Bridge.Disk

variable {ι : Type} [Fintype ι] [DecidableEq ι] {B : Matrix ι ι ℂ}
    {F : Filtration ι}

theorem invertible (h : PurePol B F) : IsUnit B := by
  obtain ⟨w,g,hg⟩ := h.signed
  have hne : (gᴴ * B * g).det ≠ 0 := by
    rw [hg.gram, Matrix.det_diagonal]
    exact Finset.prod_ne_zero_iff.mpr fun i _ => zpow_ne_zero _ (by simp)
  simp only [Matrix.det_mul, mul_ne_zero_iff] at hne
  exact (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hne.1.2)

theorem mk_pure (h : PurePol B F) (hs : B.IsSymm)
    (L : ℕ) (ht : F (-L) = ⊤) (hb : F (L+1) = ⊥) :
    Pairing.Pure ⟨B,h.herm,invertible h,L⟩ F := by
  refine ⟨hs,h.anti,ht,hb,?_,?_,?_⟩
  · intro p
    constructor
    · apply Submodule.disjoint_def.mpr
      intro x hx hx'
      change star x ∈ F (1-p) at hx'
      by_contra hn
      have pos := h.pos p hx (h.anti (by omega) hx') hn
      rw [h.orth p hx' hx,mul_zero] at pos
      exact lt_irrefl _ pos
    · rw [codisjoint_iff,eq_top_iff]
      intro x _
      obtain ⟨y,hy,hx⟩ := h.decomp p x
      exact Submodule.mem_sup.mpr ⟨y,hy,x-y,hx,add_sub_cancel _ _⟩
  · intro p x y hx hy
    exact h.orth (1-p) (by rwa [sub_sub_cancel]) hy
  · intro p x hn hx hy
    have h1 := (Complex.pos_iff.mp (h.pos p hx hy hn)).1
    rw [show (-1 : ℂ)^p = ((-1 : ℝ)^p : ℝ) by push_cast; rfl,
      Complex.re_ofReal_mul] at h1
    exact h1

end AbsoluteHodge.Bridge.ObsGeom
