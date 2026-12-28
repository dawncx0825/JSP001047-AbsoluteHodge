module

public import Polar.WeylAction
import Mathlib.Analysis.Complex.Polynomial.Basic

/-! Degree-dependent similitude of the Weyl operator. A square root
used in the normalization cancels from the final formula. -/

@[expose] public section
noncomputable section

namespace AbsoluteHodge.Polar

open OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate
open Module

/-- On the component in degree k, the Weyl operator lands in degree
2d − k. The ratio of the two normalizing factors is a^(d − k). -/
theorem weyl_comm_shift (V : DG) [Module ℂ V] [V.Linear ℂ]
    {A L F H : End ℂ V} {a : ℂ} {d k : ℤ}
    (hA : V.Graded V A) (hL : V.OfDeg V 2 L)
    (ha : a ≠ 0) (h : ∀ x, A (L x) = a • L (A x)) (t : VK.Triple L F H)
    (hH : ∀ i x, V.Deg i x → H x = ((i : ℂ) - d) • x)
    {x : V} (hx : V.Deg k x) (hw : V.Deg (2*d-k) (VK.weyl L F x)) :
    A (VK.weyl L F x) = a ^ (d-k) • VK.weyl L F (A x) := by
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq a⁻¹ (by decide : 0 < 2)
  have hn : z ≠ 0 := by
    rintro rfl
    simp at hz
    exact ha hz.symm
  have hza : z * a = z⁻¹ := by
    symm
    apply inv_eq_of_mul_eq_one_right
    rw [← mul_assoc, ← sq, hz, inv_mul_cancel₀ ha]
  have hl := rescale_raise V hL ha h d hz
  have hh := graded_level V (rescale_graded V hA d z) (w := fun i => (i : ℂ) - d) hH
  have hf := t.centralizes _ hl hh
  have e := VK.natural_weyl t.nil_e t.nil_f t.nil_e t.nil_f (rescale V A d z)
    (fun y => DFunLike.congr_fun hl.symm y) (fun y => DFunLike.congr_fun hf.symm y) x
  rw [rescale_deg V A d z hw, rescale_deg V A d z hx, map_smul,
    show 2*d-k-d = d-k by omega] at e
  apply (smul_right_inj (zpow_ne_zero (d-k) hn)).mp
  rw [smul_smul, ← mul_zpow, hza, inv_zpow, ← zpow_neg, neg_sub]
  exact e

/-- Weyl covariance in all degrees for the induced action on de Rham cohomology. -/
theorem harmonicWeyl_comm_shift {X : Type} [TopologicalSpace X] {C : Scene X}
    (g : Kahler C) [CompactSpace X] {A : End ℂ C.dR.H} {a : ℂ}
    {d : ℤ} (hd : ∀ x, (C.cdim x : ℤ) = d)
    (hA : C.dR.H.Graded C.dR.H A)
    (ha : a ≠ 0) (h : ∀ x, A (g.LHom.H x) = a • g.LHom.H (A x))
    {k : ℤ} {u : C.dR.H} (hu : C.dR.H.Deg k u) :
    A (harmonicWeyl g hd u) = a ^ (d-k) • harmonicWeyl g hd (A u) := by
  apply g.rep_injective
  rw [← harmonicExtension_rep g A, g.rep_linear, rep_harmonicWeyl, rep_harmonicWeyl,
    ← harmonicExtension_rep g A]
  exact weyl_comm_shift C.dR (harmonicExtension_graded g hA)
    (fun _ _ hy => g.deg_L hy) ha (harmonicExtension_L g h)
    g.triple (fun _ _ hy => level_of_degree g hd hy)
    (g.deg_rep_iff.mpr hu) (degree_W g hd (g.deg_rep_iff.mpr hu))

end AbsoluteHodge.Polar
