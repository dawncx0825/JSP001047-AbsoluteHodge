module
public import Bridge.DefectTensor

/-! A polynomial arc in the chosen chart lifts to the localization because
the denominator is already invertible on the actual path. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.Disk
open OAI.NumberTheory.BirchSwinnertonDyer BSD Common Plate Sing Topology Filter
open OAI.NumberTheory.Transcendence PeriodBounds.MarkedSystems PeriodBounds.ReturnBounds
open scoped BSD.Common.Analytic TensorProduct
open Polynomial

variable {W Z : Hall} {Y : QP W.A} (hY : Y.Proj)
    (F : Pass Z W) {D : Type} [TopologicalSpace D] {σ : Type}

def localCoordinates (Q : MvPolynomial σ Z.E) [Algebra (Localization.Away Q) Z.A]
    (x : Z.Mark) (i : σ) : ℂ :=
  Z.loc x (algebraMap (Localization.Away Q) Z.A
    (algebraMap (MvPolynomial σ Z.E) _ (MvPolynomial.X i)))

theorem testPath.away (Q : MvPolynomial σ Z.E)
    [Algebra (Localization.Away Q) Z.A] [IsScalarTower Z.E (Localization.Away Q) Z.A] [Module.Finite (Localization.Away Q) Z.A] [Algebra.Etale (Localization.Away Q) Z.A]
    (a : D → Z.Mark) (ha : Continuous a)
    (j : (MvPolynomial σ Z.E) →+* ℂ[X]) (hj : ∀ c : Z.E, j (MvPolynomial.C c) = C (algebraMap Z.E ℂ c))
    (k : ℂ[X] →+* C(D,ℂ)) (hk : ∀ t z, k (C z) t = z)
    (h : ∀ t i, k (j (MvPolynomial.X i)) t = localCoordinates Q (a t) i)
    {x y : D} (γ : PathQ x y) (n : ℤ) :
    testPath hY (n := n) (passEval F).continuous ((γ.push ha).push Z.loc.continuous) := by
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
  have hp : P ≠ 0 := by
    intro eh
    have hh := hu.map (Sch.plotEv ℂ x)
    change IsUnit ((Sch.plotEv ℂ x) (k P)) at hh
    simpa [eh] using hh
  let u := algebraMap ℂ[X] (Localization.Away P)
  have hj' : IsUnit ((u.comp j) Q) := IsLocalization.Away.algebraMap_isUnit P
  let i : (Localization.Away Q) →+* Localization.Away P := IsLocalization.Away.lift Q hj'
  let l : Localization.Away P →+* C(D,ℂ) := IsLocalization.Away.lift P hu
  have ei (r) : i (d r) = u (j r) := IsLocalization.Away.lift_eq Q hj' _
  have el (r) : l (u r) = k r := IsLocalization.Away.lift_eq P hu _
  refine testPath.tensor hY F hp i ?_ a ha l ?_ ?_ γ n
  · apply RingHom.ext
    intro c
    rw [RingHom.comp_apply, IsScalarTower.algebraMap_eq Z.E (MvPolynomial σ Z.E) (Localization.Away Q)]
    change i (d (MvPolynomial.C c)) = _
    rw [ei,hj]
    rfl
  · intro t z
    change l (u (C z)) t = z
    rw [el,hk]
  · apply IsLocalization.ringHom_ext (Submonoid.powers Q)
    apply RingHom.ext
    intro r
    change l (i (d r)) = f (d r)
    rw [ei,el]
    exact RingHom.congr_fun eq r

end AbsoluteHodge.Bridge.Disk
