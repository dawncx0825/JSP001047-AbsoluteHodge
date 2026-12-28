module
public import Bridge.RationalParameters
public import Geometry.Chosen

/-! The complex points of a principal open in affine space over ℚ. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge
open OAI.NumberTheory.BirchSwinnertonDyer BSD Common Plate
open OAI.NumberTheory.Transcendence MumfordTate.Spec.Patch
open scoped Common.Analytic
open MvPolynomial
variable {n : ℕ} (f : Parameters n)

abbrev domainQ := baseOpen (MvPolynomial.map (algebraMap ℚ ℂ) f)
local notation "A" => Localization.Away f
local notation "ι" => algebraMap (Parameters n) A

def principalPoint (x : domainQ f) : A →+* ℂ :=
  IsLocalization.Away.lift f (g := eval₂Hom (algebraMap ℚ ℂ) x.val)
    (isUnit_iff_ne_zero.mpr (by
      have h : eval x.val (MvPolynomial.map (algebraMap ℚ ℂ) f) ≠ 0 := x.property
      rw [eval_map] at h
      exact h))

theorem principal_eval (x : domainQ f) (a : Parameters n) :
    principalPoint f x (ι a) = eval₂Hom (algebraMap ℚ ℂ) x.val a :=
  IsLocalization.Away.lift_eq ..

def pointCoords (x : A →+* ℂ) (i : Fin n) := x (ι (MvPolynomial.X i))

theorem eval_coords (x : A →+* ℂ) :
    eval₂Hom (algebraMap ℚ ℂ) (pointCoords f x) = x.comp ι := by
  apply MvPolynomial.ringHom_ext
  · exact fun r => DFunLike.congr_fun (Subsingleton.elim
      ((eval₂Hom (algebraMap ℚ ℂ) (pointCoords f x)).comp MvPolynomial.C)
      ((x.comp ι).comp MvPolynomial.C)) r
  · exact fun _ => eval₂Hom_X' ..

def principalInv (x : A →+* ℂ) : domainQ f :=
  ⟨pointCoords f x,by
    change eval (pointCoords f x) (MvPolynomial.map (algebraMap ℚ ℂ) f) ≠ 0
    rw [eval_map]
    change eval₂Hom (algebraMap ℚ ℂ) (pointCoords f x) f ≠ 0
    rw [eval_coords]
    exact ((IsLocalization.Away.algebraMap_isUnit f).map x).ne_zero⟩

theorem principal_continuous : Continuous (principalPoint f) := by
  apply continuous_ringHom_iff.mpr
  intro a
  obtain ⟨m,b,h⟩ := IsLocalization.Away.surj f a
  have hw (c : Parameters n) : Continuous (fun x : domainQ f => principalPoint f x (ι c)) := by
    simp only [principal_eval]
    exact ((MvPolynomial.map (algebraMap ℚ ℂ) c).continuous_eval.comp
      (continuous_subtype_val (p := fun x => x ∈ domainQ f))).congr fun x => eval_map ..
  have hn (x : domainQ f) : principalPoint f x (ι f) ≠ 0 :=
    ((IsLocalization.Away.algebraMap_isUnit f).map (principalPoint f x)).ne_zero
  apply ((hw b).div ((hw f).pow m) (fun x => pow_ne_zero m (hn x))).congr
  intro x
  have he := congrArg (principalPoint f x) h
  rw [map_mul,map_pow] at he
  exact ((eq_div_iff (pow_ne_zero m (hn x))).mpr he).symm

def principalPoints : domainQ f ≃ₜ (A →+* ℂ) where
  toFun := principalPoint f
  invFun := principalInv f
  left_inv x := Subtype.ext (funext fun i =>
    (principal_eval f x (MvPolynomial.X i)).trans (eval₂Hom_X' ..))
  right_inv x := IsLocalization.ringHom_ext (Submonoid.powers f)
    ((RingHom.ext (principal_eval f (principalInv f x))).trans (eval_coords f x))
  continuous_toFun := principal_continuous f
  continuous_invFun := (continuous_pi fun i =>
    (continuous_ringHom_iff.mp (continuous_id (X := A →+* ℂ))) (ι (MvPolynomial.X i))).subtype_mk _

theorem principal_independent (x : A →+* ℂ) (h : Function.Injective (x.comp ι)) :
    AlgebraicIndependent ℚ ((principalPoints f).symm x).val := by
  rw [← eval_coords] at h
  exact algebraicIndependent_iff_injective_aeval.mpr h

end AbsoluteHodge.Bridge
