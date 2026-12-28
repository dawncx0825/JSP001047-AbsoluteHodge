module
public import Bridge.DefectHorizontalTensor

/-! A polynomial arc in the chosen chart lifts to the localization because
the denominator is already invertible on the actual path. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.Disk
open OAI.NumberTheory.BirchSwinnertonDyer BSD Common Plate Sing Topology Filter
open OAI.NumberTheory.Transcendence PeriodBounds.MarkedSystems PeriodBounds.ReturnBounds
open scoped BSD.Common.Analytic TensorProduct
open Polynomial

set_option maxHeartbeats 950000
variable {Z : Hall} {Y : QP Z.A} (hY : Y.Proj) {D : Set ℂ} {σ : Type}

include hY in
theorem horizontal_away (hD : IsOpen D) (Q : MvPolynomial σ Z.E)
    [Algebra (Localization.Away Q) Z.A] [IsScalarTower Z.E (Localization.Away Q) Z.A] [Module.Finite (Localization.Away Q) Z.A] [Algebra.Etale (Localization.Away Q) Z.A]
    (a : D → Z.Mark) (ha : Continuous a)
    (j : (MvPolynomial σ Z.E) →+* ℂ[X]) (hj : ∀ c : Z.E, j (MvPolynomial.C c) = C (algebraMap Z.E ℂ c))
    (k : ℂ[X] →+* C(D,ℂ)) (hk : ∀ t z, k (C z) t = z)
    (h : ∀ t i, k (j (MvPolynomial.X i)) t = localCoordinates Q (a t) i)
    (hx : ∀ t : D, k X t = t) :
    Horizontal Y (diskParam a ha) := by
  let f := (curveTrace a ha).comp (algebraMap (Localization.Away Q) Z.A)
  let d := algebraMap (MvPolynomial σ Z.E) (Localization.Away Q)
  have eq : k.comp j = f.comp d := by
    apply MvPolynomial.ringHom_ext
    · intro c
      ext t
      rw [RingHom.comp_apply,hj,hk]
      have ec : algebraMap (Localization.Away Q) Z.A (d (MvPolynomial.C c)) = algebraMap Z.E Z.A c := by
        rw [IsScalarTower.algebraMap_eq Z.E (Localization.Away Q) Z.A, RingHom.comp_apply,
          IsScalarTower.algebraMap_eq Z.E (MvPolynomial σ Z.E) (Localization.Away Q)]
        rfl
      change _ = Z.loc (a t) (algebraMap (Localization.Away Q) Z.A (d (MvPolynomial.C c)))
      rw [ec,Sol.commutes]
    · intro i
      exact ContinuousMap.ext fun t => h t i
  have hu : IsUnit (k (j Q)) := (RingHom.congr_fun eq Q).symm ▸
    ((IsLocalization.Away.algebraMap_isUnit Q (S := (Localization.Away Q))).map f)
  let P := j Q
  let u := algebraMap ℂ[X] (Localization.Away P)
  have hj' : IsUnit ((u.comp j) Q) := IsLocalization.Away.algebraMap_isUnit P
  let i : (Localization.Away Q) →+* Localization.Away P := IsLocalization.Away.lift Q hj'
  let l : Localization.Away P →+* C(D,ℂ) := IsLocalization.Away.lift P hu
  have ei (r) : i (d r) = u (j r) := IsLocalization.Away.lift_eq Q hj' _
  have el (r) : l (u r) = k r := IsLocalization.Away.lift_eq P hu _
  intro E _ _ L
  refine horizontal_tensor hY hD i a ha l ?_ ?_ ?_ L
  · intro t z
    change l (u (C z)) t = z
    rw [el,hk]
  · apply IsLocalization.ringHom_ext (Submonoid.powers Q)
    apply RingHom.ext
    intro r
    change l (i (d r)) = f (d r)
    rw [ei,el]
    exact RingHom.congr_fun eq r

  · intro t
    change l (u X) t = _
    rw [el,hx]

include hY in
theorem horizontal_chart (Q : MvPolynomial σ Z.E)
    [Algebra (Localization.Away Q) Z.A] [IsScalarTower Z.E (Localization.Away Q) Z.A]
    [Module.Finite (Localization.Away Q) Z.A] [Algebra.Etale (Localization.Away Q) Z.A]
    (hD : IsOpen D) (a : D → Z.Mark) (ha : Continuous a) (x v : σ → ℂ)
    (he : ∀ t : D, localCoordinates Q (a t) = x + t.val • v) :
    Horizontal Y (diskParam a ha) := by
  let c := (Polynomial.C : ℂ →+* ℂ[X]).comp (algebraMap Z.E ℂ)
  let b : σ → ℂ[X] := fun i => C (x i) + X*C (v i)
  let j := MvPolynomial.eval₂Hom c b
  let k : ℂ[X] →+* C(D,ℂ) :=
    Sch.curveHom (fun t : D => evalRingHom (t.val:ℂ)) (fun p => by
      change Continuous fun t : D => eval (t.val:ℂ) p
      fun_prop)
  intro E _ _ L
  refine horizontal_away hY hD Q a ha j ?_ k ?_ ?_ ?_ L
  · intro z
    exact MvPolynomial.eval₂Hom_C _ _ _
  · intro t z
    exact eval_C
  · intro t i
    have e : j (MvPolynomial.X i) = b i := MvPolynomial.eval₂Hom_X' _ _ _
    rw [e,he]
    change eval t.val (b i) = (x + t.val • v) i
    simp [b]
    exact mul_comm _ _
  · intro t
    exact eval_X

end AbsoluteHodge.Bridge.Disk
