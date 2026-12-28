module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.DGBasic
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.VK.Weyl
import Mathlib.Analysis.Complex.Polynomial.Basic

/-! A similitude for the raising operator commutes with the Weyl operator
in middle degree. We normalize each degree separately, using only the
finite support of each vector. No dimension bound on the space is needed. -/

@[expose] public section
noncomputable section

namespace AbsoluteHodge.Polar

open OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate
open Module

variable (V : DG) [Module ℂ V] [V.Linear ℂ]

/-- Normalize a graded endomorphism, keeping degree d unchanged. -/
def rescale (A : End ℂ V) (d : ℤ) (z : ℂ) : End ℂ V := by
  let F (k : ℤ) : End ℂ V := z ^ (k - d) • A
  have fin (x : V) : Function.HasFiniteSupport (fun k => F k (V.part k x)) :=
    (V.finite_part x).subset fun k (hk : F k (V.part k x) ≠ 0) (h : V.part k x = 0) =>
      hk (by rw [h, map_zero])
  exact {
    toFun := fun x => ∑ᶠ k, F k (V.part k x)
    map_add' := by intros; simp only [map_add]; exact finsum_add_distrib (fin _) (fin _)
    map_smul' := by simp [smul_finsum' _ (fin _)]
  }

variable {A L H W F : End ℂ V} {d : ℤ} {a : ℂ}

theorem rescale_deg (A : End ℂ V) (d : ℤ) (z : ℂ) {k : ℤ} {x : V} (hx : V.Deg k x) :
    rescale V A d z x = z ^ (k - d) • A x := by
  change (∑ᶠ i, (z ^ (i - d) • A : End ℂ V) (V.part i x)) = _
  rw [finsum_eq_single _ k (fun i hi => by rw [hx.eq_zero hi, map_zero]), hx.eq]
  rfl

theorem rescale_middle (A : End ℂ V) (z : ℂ) {x : V} (hx : V.Deg d x) :
    rescale V A d z x = A x := by
  rw [rescale_deg V A d z hx, sub_self, zpow_zero, one_smul]

theorem rescale_graded (hA : V.Graded V A) (d : ℤ) (z : ℂ) :
    V.Graded V (rescale V A d z) := by
  intro k x hx
  rw [rescale_deg V A d z hx]
  exact (hA hx).smul _

theorem rescale_raise (hL : V.OfDeg V 2 L)
    (ha : a ≠ 0) (h : ∀ x, A (L x) = a • L (A x)) (d : ℤ)
    {z : ℂ} (hz : z ^ 2 = a⁻¹) :
    L * rescale V A d z = rescale V A d z * L := by
  have hn : z ≠ 0 := by
    rintro rfl
    simp at hz
    exact ha hz.symm
  ext x
  induction x using DG.induction with
  | add x y hx hy => rw [map_add, hx, hy, map_add]
  | deg k x hx =>
    rw [End.mul_apply, End.mul_apply, rescale_deg V A d z hx,
      rescale_deg V A d z (hL hx), h, map_smul, smul_smul,
      show k + 2 - d = (k - d) + 2 by omega, zpow_add₀ hn, mul_assoc]
    have hh : z ^ (2 : ℤ) = a⁻¹ := by simpa using hz
    rw [hh, inv_mul_cancel₀ ha, mul_one]

/-- The normalization works for arbitrary multipliers, since ℂ is algebraically closed. -/
theorem exists_rescale (hA : V.Graded V A) (hL : V.OfDeg V 2 L)
    (ha : a ≠ 0) (h : ∀ x, A (L x) = a • L (A x)) (d : ℤ) :
    ∃ B : End ℂ V, V.Graded V B ∧ L * B = B * L ∧ ∀ x, V.Deg d x → B x = A x := by
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq a⁻¹ (by decide : 0 < 2)
  exact ⟨rescale V A d z, rescale_graded V hA d z, rescale_raise V hL ha h d hz,
    fun _ hx => rescale_middle V A z hx⟩

omit [V.Linear ℂ] in
theorem graded_level (hA : V.Graded V A) {w : ℤ → ℂ}
    (hH : ∀ k x, V.Deg k x → H x = w k • x) : H * A = A * H := by
  ext x
  induction x using DG.induction with
  | add x y hx hy => rw [map_add, hx, hy, map_add]
  | deg k x hx => rw [End.mul_apply, End.mul_apply, hH k _ (hA hx), hH k x hx, map_smul]

theorem commute_middle (hA : V.Graded V A) (hL : V.OfDeg V 2 L)
    (ha : a ≠ 0) (h : ∀ x, A (L x) = a • L (A x)) {w : ℤ → ℂ}
    (hH : ∀ k x, V.Deg k x → H x = w k • x)
    (hw : ∀ B : End ℂ V, L * B = B * L → H * B = B * H → ∀ x, B (W x) = W (B x))
    {x : V} (hx : V.Deg d x) (hWx : V.Deg d (W x)) : A (W x) = W (A x) := by
  obtain ⟨B, hb, hl, hd⟩ := exists_rescale V hA hL ha h d
  rw [← hd _ hWx, ← hd _ hx, hw B hl (graded_level V hb hH)]

/-- The genuine Weyl operator preserves the zero-weight degree. -/
theorem weyl_deg_middle (t : VK.Triple L F H)
    (hH : ∀ k x, V.Deg k x → H x = ((k : ℂ) - d) • x)
    {x : V} (hx : V.Deg d x) : V.Deg d (VK.weyl L F x) := by
  have hw := t.wt_weyl (hH d x hx)
  rw [sub_self, neg_zero, zero_smul] at hw
  have hg : V.Graded V H := by
    intro k y hy
    rw [hH k y hy]
    exact hy.smul _
  apply DG.part_ext
  intro k
  by_cases he : k = d
  · simp [he]
  · have h0 := hg.part k (VK.weyl L F x)
    rw [hw, map_zero, hH k _ (V.deg_part k _)] at h0
    have hn : (k : ℂ) - d ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast he)
    rw [DG.part_part, ite_eq_right he]
    exact (smul_eq_zero.mp h0.symm).resolve_left hn |>.symm

/-- Similitudes of the Lefschetz operator preserve the middle Weyl correction. -/
theorem weyl_comm_middle (hA : V.Graded V A) (hL : V.OfDeg V 2 L)
    (ha : a ≠ 0) (h : ∀ x, A (L x) = a • L (A x)) (t : VK.Triple L F H)
    (hH : ∀ k x, V.Deg k x → H x = ((k : ℂ) - d) • x)
    {x : V} (hx : V.Deg d x) : A (VK.weyl L F x) = VK.weyl L F (A x) := by
  refine commute_middle V hA hL ha h (w := fun k => (k : ℂ) - d) hH ?_ hx
    (weyl_deg_middle V t hH hx)
  intro B hb hc
  have hf := t.centralizes B hb hc
  exact VK.natural_weyl t.nil_e t.nil_f t.nil_e t.nil_f B
    (fun y => DFunLike.congr_fun hb.symm y) (fun y => DFunLike.congr_fun hf.symm y)

end AbsoluteHodge.Polar
