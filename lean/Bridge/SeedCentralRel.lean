module
public import Bridge.SeedPoles

/-! Fiberwise central injection modulo ambient restrictions over
the varying base, with arbitrary coefficients. -/
@[expose] public noncomputable section
set_option maxHeartbeats 1300000
namespace AbsoluteHodge.Bridge.Affine.Pencil
open AlgebraicGeometry CategoryTheory Limits Set ProjectiveLine SFT Topology
open OAI.NumberTheory.Transcendence MumfordTate.M Betti
open Disk.Layers
open scoped unitInterval
namespace Fiber
variable {A : Type} [CommRing A] (F : Fiber A)
variable [AnRegular] (R : Type) [Ring R] (i : ℤ)

def uncut : subH R F.bdry i ≃ₗ[R] relCohom R (subIncl F.corner.inside) i :=
  (LinearEquiv.ofBijective _ (F.corner_bijective R i)).symm

def central : subH R F.bdry i →ₗ[R] cohom R F.special i :=
  πH R (subIncl F.corner.inside) i ∘ₗ (F.uncut R i).toLinearMap

def reduced : subH R F.bdry i →ₗ[R]
    cohom R F.special i ⧸ LinearMap.range (pullH R (subVal F.special) i) :=
  (LinearMap.range (pullH R (subVal F.special) i)).mkQ ∘ₗ F.central R i

variable {R i}

theorem no_ambient {x : subH R F.bdry i} {w : cohom R (F.total.pt F.s) i}
    (h : F.central R i x = pullH R (subVal F.special) i w) : x = 0 := by
  obtain ⟨p,h0,h1,hp⟩ := F.motion
  have he : F.corner.read R i (F.uncut R i x) = 0 :=
    (F.corner.trace p h0 h1 hp).recover (x := F.uncut R i x) h
  exact ((LinearEquiv.ofBijective _ (F.corner_bijective R i)).apply_symm_apply x).symm.trans he

theorem injective_reduced : Function.Injective (F.reduced R i) := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  change (LinearMap.range _).mkQ (F.central R i x) = 0 at hx
  obtain ⟨w,hw⟩ := (Submodule.Quotient.mk_eq_zero _).mp hx
  exact F.no_ambient hw.symm

theorem injective_central : Function.Injective (F.central R i) :=
  fun _ _ h => F.injective_reduced
    (congrArg (LinearMap.range (pullH R (subVal F.special) i)).mkQ h)

theorem survives {M N : Type} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    (sp : cohom R F.special i →ₗ[R] M) (proj : M →ₗ[R] N)
    (inj : Function.Injective sp)
    (amb : LinearMap.ker proj ≤ LinearMap.range (sp ∘ₗ pullH R (subVal F.special) i)) :
    Function.Injective (proj ∘ₗ sp ∘ₗ F.central R i) := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  obtain ⟨w,hw⟩ := amb (show sp (F.central R i x) ∈ LinearMap.ker proj from hx)
  exact F.no_ambient (w := w) (inj hw.symm)

#print axioms injective_reduced
#print axioms injective_central
#print axioms survives
end Fiber
end AbsoluteHodge.Bridge.Affine.Pencil
