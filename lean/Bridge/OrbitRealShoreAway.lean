module
public import Bridge.OrbitRealShoreCoords

/-! Solutions of the normalized cover over a punctured point agree with those of the original cover. This identification is exact on the normalization ring. -/
@[expose] public noncomputable section
set_option maxHeartbeats 720000
namespace AbsoluteHodge.Bridge.Disk.Shore
open AlgebraicGeometry CategoryTheory Set Filter Topology Matrix
open OAI.NumberTheory.Transcendence PeriodBounds PeriodBounds.MarkedSystems Puiseux
open CommAlgCat

variable {R L B A : Type} [CommRing R] [CommRing L] [CommRing B] [CommRing A]

def adjust {x y : R →+* ℂ} (e : x = y) (A : Type) [CommRing A] [Algebra R A] :
    Sol x A ≃ Sol y A where
  toFun u := ⟨u.toRingHom,fun i => (u.commutes i).trans (DFunLike.congr_fun e i)⟩
  invFun u := ⟨u.toRingHom,fun i => (u.commutes i).trans (DFunLike.congr_fun e.symm i)⟩
  left_inv _ := rfl
  right_inv _ := rfl

variable [Algebra R L] (r : R) [IsLocalization.Away r L]
    {x : L →+* ℂ} {y : R →+* ℂ}

def removeZero (e : ∀ a, x (algebraMap R L a) = y a) (A B : Type) [CommRing A] [CommRing B] [Algebra R B]
    [Algebra R A] [Algebra L A] [Algebra B A]
    [IsScalarTower R L A] [IsScalarTower R B A]
    [IsLocalization.Away (algebraMap R B r) A] : Sol x A ≃ Sol y B := by
  let m (u : Sol x A) : Sol y B :=
    ⟨u.toRingHom.comp (algebraMap B A),fun i => by
      rw [RingHom.comp_apply,← IsScalarTower.algebraMap_apply,
        IsScalarTower.algebraMap_apply R L A,u.commutes',e]⟩
  refine Equiv.ofBijective m ⟨fun u v h => ?_,fun v => ?_⟩
  · have g : u.toRingHom = v.toRingHom :=
      IsLocalization.ringHom_ext (Submonoid.powers (algebraMap R B r)) (congrArg Sol.toRingHom h)
    exact Sol.ext fun i => DFunLike.congr_fun g i
  · have unit : IsUnit (v.toRingHom (algebraMap R B r)) := by
      rw [v.commutes',← e]
      exact (IsLocalization.Away.algebraMap_isUnit r).map x
    let u : A →+* ℂ := IsLocalization.Away.lift _ unit
    have g : u.comp (algebraMap L A) = x := by
      apply IsLocalization.ringHom_ext (Submonoid.powers r)
      refine RingHom.ext fun i => ?_
      rw [RingHom.comp_apply,RingHom.comp_apply,← IsScalarTower.algebraMap_apply,
        IsScalarTower.algebraMap_apply R B A,RingHom.comp_apply,e]
      exact (IsLocalization.Away.lift_eq _ unit _).trans (v.commutes i)
    exact ⟨⟨u,DFunLike.congr_fun g⟩,Sol.ext fun i => IsLocalization.Away.lift_eq _ unit _⟩

end AbsoluteHodge.Bridge.Disk.Shore
