module
public import Bridge.DefectTest

/-! Base change of a finite étale chart along a parametrized algebraic line.
The path itself supplies the required complex point on the base change. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.Disk
open OAI.NumberTheory.BirchSwinnertonDyer BSD Common Plate Sing Topology Filter
open OAI.NumberTheory.Transcendence PeriodBounds.MarkedSystems PeriodBounds.ReturnBounds
open scoped BSD.Common.Analytic TensorProduct
open Polynomial

variable {W Z : Hall} {Y : QP W.A} (hY : Y.Proj)
    (F : Pass Z W) {D : Type} [TopologicalSpace D]

theorem testPath.tensor {U : Type} [CommRing U] [Algebra Z.E U] [Algebra U Z.A]
    [IsScalarTower Z.E U Z.A] [Module.Finite U Z.A] [Algebra.Etale U Z.A]
    {P : ℂ[X]} (hp : P ≠ 0) (i : U →+* Localization.Away P)
    (hi : i.comp (algebraMap Z.E U) = (openLine P).comp (algebraMap Z.E ℂ))
    (a : D → Z.Mark) (ha : Continuous a)
    (k : Localization.Away P →+* C(D,ℂ)) (hk : ∀ t z, k (openLine P z) t = z)
    (h : k.comp i = (curveTrace a ha).comp (algebraMap U Z.A))
    {x y : D} (γ : PathQ x y) (n : ℤ) :
    testPath hY (n := n) (passEval F).continuous ((γ.push ha).push Z.loc.continuous) := by
  let A := Localization.Away P
  letI : Algebra U A := i.toAlgebra
  let S := A ⊗[U] Z.A
  let u := algebraMap A S
  let b : Z.A →ₐ[U] S := Algebra.TensorProduct.includeRight
  have hu : u.IsEtCover := .algebra_map
  have hb : b.toRingHom.comp (algebraMap Z.E Z.A) =
      (u.comp (openLine P)).comp (algebraMap Z.E ℂ) := by
    rw [IsScalarTower.algebraMap_eq Z.E U Z.A]
    apply RingHom.ext
    intro c
    refine (b.commutes _).trans ?_
    rw [IsScalarTower.algebraMap_eq U A S]
    exact congrArg u (RingHom.congr_fun hi c)
  letI : Algebra U C(D,ℂ) := (k.comp i).toAlgebra
  let l : A →ₐ[U] C(D,ℂ) := { k with commutes' := fun _ => rfl }
  let r : Z.A →ₐ[U] C(D,ℂ) :=
    { curveTrace a ha with commutes' := fun c => RingHom.congr_fun h.symm c }
  let j : S →ₐ[U] C(D,ℂ) := Algebra.TensorProduct.lift l r fun _ _ => Commute.all _ _
  apply testPath.line hY F hp u hu b.toRingHom hb a ha j.toRingHom _ _ γ n
  · intro t z
    have hl : j (u (openLine P z)) = k (openLine P z) := by
      change j ((openLine P z) ⊗ₜ[U] (1:Z.A)) = _
      unfold j
      rw [Algebra.TensorProduct.lift_tmul,map_one,mul_one]
      rfl
    exact (congrArg (fun w : C(D,ℂ) => w t) hl).trans (hk t z)
  · intro q
    change j ((1:A) ⊗ₜ[U] q) = _
    unfold j
    rw [Algebra.TensorProduct.lift_tmul,map_one,one_mul]
    rfl

end AbsoluteHodge.Bridge.Disk
