module
public import Bridge.DefectHorizontal

/-! Base change of a finite étale chart along a parametrized algebraic line.
The path itself supplies the required complex point on the base change. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.Disk
open OAI.NumberTheory.BirchSwinnertonDyer BSD Common Plate Sing Topology Filter
open OAI.NumberTheory.Transcendence PeriodBounds.MarkedSystems PeriodBounds.ReturnBounds
open scoped BSD.Common.Analytic TensorProduct
open Polynomial

set_option maxHeartbeats 1000000
variable {Z : Hall} {Y : QP Z.A} (hY : Y.Proj) {D : Set ℂ}

def diskParam (a : D → Z.Mark) (ha : Continuous a) : Param Z.A D :=
  Param.of (markEval Z ∘ a) (fun r => (Sol.continuous_apply r).comp (Z.loc.continuous.comp ha))

include hY in
theorem horizontal_tensor {U : Type} [CommRing U] [Algebra Z.E U] [Algebra U Z.A]
    [IsScalarTower Z.E U Z.A] [Module.Finite U Z.A] [Algebra.Etale U Z.A]
    (hD : IsOpen D) {P : ℂ[X]} (i : U →+* Localization.Away P)
    (a : D → Z.Mark) (ha : Continuous a)
    (k : Localization.Away P →+* C(D,ℂ)) (hk : ∀ t z, k (openLine P z) t = z)
    (h : k.comp i = (curveTrace a ha).comp (algebraMap U Z.A))
    (hx : ∀ t : D, k (algebraMap ℂ[X] (Localization.Away P) X) t = t) :
    Horizontal Y (diskParam a ha) := by
  let A := Localization.Away P
  letI : Algebra U A := i.toAlgebra
  let S := A ⊗[U] Z.A
  let u := algebraMap A S
  let b : Z.A →ₐ[U] S := Algebra.TensorProduct.includeRight
  have hu : u.IsEtCover := .algebra_map
  letI : Algebra U C(D,ℂ) := (k.comp i).toAlgebra
  let l : A →ₐ[U] C(D,ℂ) := { k with commutes' := fun _ => rfl }
  let r : Z.A →ₐ[U] C(D,ℂ) :=
    { curveTrace a ha with commutes' := fun c => RingHom.congr_fun h.symm c }
  let j : S →ₐ[U] C(D,ℂ) := Algebra.TensorProduct.lift l r fun _ _ => Commute.all _ _
  let σ : Param S D := Param.of (fun t : D => (Sch.plotEv ℂ t).comp j.toRingHom)
    (fun r => (j r).continuous)
  have eq (r : Z.A) : j (b r) = curveTrace a ha r := by
    change j ((1:A) ⊗ₜ[U] r) = _
    unfold j
    rw [Algebra.TensorProduct.lift_tmul,map_one,one_mul]
    rfl
  have e : diskParam a ha = σ.pre b.toRingHom := by
    apply Param.of_eq
    funext t
    exact RingHom.ext (fun r => congrArg (fun w : C(D,ℂ) => w t) (eq r).symm)
  rw [e]
  change Horizontal (Y.bc b.toRingHom) σ
  apply horizontal_sheet (hY.bc b.toRingHom) σ u hu hD
  have left (v : A) (t : D) : (σ.pre u) t v = k v t := by
    have hl : j (u v) = k v := by
      change j (v ⊗ₜ[U] (1:Z.A)) = _
      unfold j
      rw [Algebra.TensorProduct.lift_tmul,map_one,mul_one]
      rfl
    exact congrArg (fun w : C(D,ℂ) => w t) hl
  exact Param.onLine _ P (.id ℂ) (fun t z => (left _ t).trans (hk t z))
    (fun t => (left _ t).trans (hx t))

end AbsoluteHodge.Bridge.Disk
