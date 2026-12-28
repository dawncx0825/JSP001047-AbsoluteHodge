module
public import Bridge.ObsTransversal
public import Bridge.RationalOpen

/-! On every complex affine line in a principal rational open the
restricted projective family satisfies Griffiths transversality. -/
@[expose] public noncomputable section
set_option maxHeartbeats 750000
namespace AbsoluteHodge.Bridge.ObsGeom
open OAI.NumberTheory.BirchSwinnertonDyer BSD Common Plate Sing
open OAI.NumberTheory.Transcendence MumfordTate.Spec Curves
open AbsoluteHodge.Bridge.Disk
open Polynomial
open scoped Common.Analytic

variable {R A : Type} [CommRing R] [TopologicalSpace A] {U : Set ℂ}

def lineParam (s : C(A,R →+* ℂ)) (a : U → A) (ha : Continuous a) : Param R U :=
  Param.of (s ∘ a) ((continuous_ringHom_iff.mp (s.continuous.comp ha)))

variable {r : ℕ} (f : Parameters r)

def points : C(domainQ f,Localization.Away f →+* ℂ) :=
  ⟨principalPoint f,principal_continuous f⟩

theorem horizontal_line {Y : QP (Localization.Away f)} (h : Y.Proj)
    (ho : IsOpen U) (a : U → domainQ f) (ha : Continuous a) (x v : Fin r → ℂ)
    (he : ∀ t : U, (a t).val = x + t.val • v) :
    Horizontal Y (lineParam (points f) a ha) := by
  let c := (Polynomial.C : ℂ →+* ℂ[X]).comp (algebraMap ℚ ℂ)
  let b : Fin r → ℂ[X] := fun i => C (x i) + X*C (v i)
  let j := MvPolynomial.eval₂Hom c b
  let k : ℂ[X] →+* C(U,ℂ) :=
    Sch.curveHom (fun t : U => evalRingHom (t.val:ℂ)) (fun p => by
      change Continuous fun t : U => eval (t.val:ℂ) p
      fun_prop)
  let d := algebraMap (Parameters r) (Localization.Away f)
  have eq (t : U) : ((Sch.plotEv ℂ t).comp k).comp j = (principalPoint f (a t)).comp d := by
    apply MvPolynomial.ringHom_ext
    · intro z
      rw [RingHom.comp_apply,RingHom.comp_apply,RingHom.comp_apply,principal_eval,MvPolynomial.eval₂Hom_C]
      rw [MvPolynomial.eval₂Hom_C]
      exact eval_C
    · intro i
      rw [RingHom.comp_apply,RingHom.comp_apply,RingHom.comp_apply,principal_eval,MvPolynomial.eval₂Hom_X',he]
      rw [MvPolynomial.eval₂Hom_X']
      change eval t.val (b i) = (x + t.val • v) i
      simp [b]
      exact mul_comm _ _
  let P := j f
  let u := algebraMap ℂ[X] (Localization.Away P)
  have hj : IsUnit ((u.comp j) f) := IsLocalization.Away.algebraMap_isUnit P
  let g : Localization.Away f →+* Localization.Away P := IsLocalization.Away.lift f hj
  have hu : IsUnit (k P) := by
    let w := Sch.curveHom (fun t : U => principalPoint f (a t))
      (continuous_ringHom_iff.mp ((principal_continuous f).comp ha))
    have hh : k P = w (d f) := ContinuousMap.ext fun t => RingHom.congr_fun (eq t) f
    rw [hh]
    exact (IsLocalization.Away.algebraMap_isUnit f).map w
  let l : Localization.Away P →+* C(U,ℂ) := IsLocalization.Away.lift P hu
  have el (w) : l (u w) = k w := IsLocalization.Away.lift_eq P hu _
  let τ : Param (Localization.Away P) U := Param.of
    (fun t => (Sch.plotEv ℂ t).comp l) (fun w => (l w).continuous)
  have ht : τ.OnLine := by
    apply Param.onLine _ P (.id ℂ)
    · intro t z
      change l (u (C z)) t = _
      rw [el]
      exact eval_C
    · intro t
      change l (u X) t = _
      rw [el]
      exact eval_X
  have e : lineParam (points f) a ha = τ.pre g := by
    apply Param.of_eq
    funext t
    apply IsLocalization.ringHom_ext (Submonoid.powers f)
    apply RingHom.ext
    intro w
    change principalPoint f (a t) (d w) = l (g (d w)) t
    have eg : g (d w) = u (j w) := IsLocalization.Away.lift_eq f hj _
    rw [eg,el]
    exact (RingHom.congr_fun (eq t) w).symm
  rw [e]
  change Horizontal (Y.bc g) τ
  exact (h.bc g).gm ho ht

end AbsoluteHodge.Bridge.ObsGeom
