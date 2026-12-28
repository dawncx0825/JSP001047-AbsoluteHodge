module
public import Bridge.ObsTriple
public import Polar.Rescale
import Mathlib.Analysis.Complex.Polynomial.Basic

/-! Extend the degree-dependent Weyl covariance to arbitrary complex
field automorphisms. The square root used in the proof cancels. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.ObsGeom
open OAI.NumberTheory.BirchSwinnertonDyer BSD Plate VK
open Module AbsoluteHodge.Polar

variable (V : DG) [Module ℂ V] [V.Linear ℂ]

theorem rescale_cancel (d : ℤ) {z : ℂ} (hz : z ≠ 0) (x : V) :
    rescale V LinearMap.id d z⁻¹ (rescale V LinearMap.id d z x) = x := by
  induction x using DG.induction with
  | add x y hx hy => rw [map_add,map_add,hx,hy]
  | deg k x hx =>
    rw [rescale_deg V _ _ _ hx,LinearMap.id_apply,map_smul,rescale_deg V _ _ _ hx,
      LinearMap.id_apply,smul_smul,inv_zpow,mul_inv_cancel₀ (zpow_ne_zero _ hz),one_smul]

def grading (d : ℤ) {z : ℂ} (hz : z ≠ 0) : V ≃ₗ[ℂ] V where
  __ := rescale V LinearMap.id d z
  invFun := rescale V LinearMap.id d z⁻¹
  left_inv := rescale_cancel V d hz
  right_inv x := by simpa using rescale_cancel V d (inv_ne_zero hz) x

theorem grading_apply (d : ℤ) {z : ℂ} (hz : z ≠ 0) {k : ℤ} {x : V} (hx : V.Deg k x) :
    grading V d hz x = z^(k-d) • x := rescale_deg V _ d z hx

theorem weyl_semilinear {e f h : End ℂ V} {a : ℂ} {d k : ℤ}
    (τ ρ : ℂ →+* ℂ) [RingHomInvPair τ ρ] [RingHomInvPair ρ τ] (A : V ≃ₛₗ[τ] V)
    (hA : V.Graded V A) (he : V.OfDeg V 2 e) (ha : a ≠ 0)
    (hc : ∀ x, A (e x) = a • e (A x)) (t : Triple e f h)
    (hh : ∀ i x, V.Deg i x → h x = ((i : ℂ) - d) • x)
    {x : V} (hx : V.Deg k x) (hw : V.Deg (2*d-k) (weyl e f x)) :
    A (weyl e f x) = a ^ (d-k) • weyl e f (A x) := by
  obtain ⟨z,hz⟩ := IsAlgClosed.exists_pow_nat_eq a⁻¹ (by decide : 0 < 2)
  have hn : z ≠ 0 := by
    rintro rfl
    simp at hz
    exact ha hz.symm
  let g : V ≃ₛₗ[τ] V := A.trans (grading V d hn)
  have ge {i u} (hu : V.Deg i u) : g u = z^(i-d) • A u := grading_apply V d hn (hA hu)
  have gl (u : V) : g (e u) = e (g u) := by
    induction u using DG.induction with
    | add x y hx hy => rw [map_add,map_add,hx,hy,map_add,map_add]
    | deg i u hu =>
      rw [ge (he hu),ge hu,hc,map_smul,smul_smul,show i+2-d = i-d + 2 by omega,
        zpow_add₀ hn,mul_assoc,show z^(2:ℤ) = a⁻¹ by simpa using hz,inv_mul_cancel₀ ha,mul_one]
  have gh (u : V) : g (h u) = h (g u) := by
    induction u using DG.induction with
    | add x y hx hy => rw [map_add,map_add,hx,hy,map_add,map_add]
    | deg i u hu =>
      rw [hh i u hu,map_smulₛₗ,map_sub,map_intCast,map_intCast,hh i (g u) (by rw [ge hu]; exact (hA hu).smul _)]
  have hgf := t.equiv t g gl gh
  have eq := natural_weyl t.nil_e t.nil_f t.nil_e t.nil_f g gl hgf x
  have hza : z * a = z⁻¹ := by
    symm
    apply inv_eq_of_mul_eq_one_right
    rw [← mul_assoc,← sq,hz,inv_mul_cancel₀ ha]
  rw [ge hw,ge hx,map_smul,show 2*d-k-d = d-k by omega] at eq
  apply (smul_right_inj (zpow_ne_zero (d-k) hn)).mp
  rw [smul_smul,← mul_zpow,hza,inv_zpow,← zpow_neg,neg_sub]
  exact eq

end AbsoluteHodge.Bridge.ObsGeom
