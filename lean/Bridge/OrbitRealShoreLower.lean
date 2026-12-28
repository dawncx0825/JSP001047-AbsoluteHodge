module
public import Bridge.OrbitRealShoreTop
public import Mathlib.RingTheory.Etale.Finite

/-! For finite étale base change, solutions vary continuously and the solution relation respects coefficient conjugation. -/
@[expose] public noncomputable section
set_option maxHeartbeats 720000
namespace AbsoluteHodge.Bridge.Disk.Shore
open AlgebraicGeometry CategoryTheory Set Filter Topology Matrix
open OAI.NumberTheory.Transcendence PeriodBounds PeriodBounds.MarkedSystems Puiseux
open CommAlgCat

open scoped TensorProduct
variable {R A : Type} [CommRing R] [CommRing A] (f : R →+* A)
    (K : Type) [CommRing K] [Algebra R K] [Algebra.Etale R K] [Module.Finite R K]

abbrev fiber : FiniteEtale.{0} A :=
  letI := f.toAlgebra
  FiniteEtale.of A (A ⊗[R] K)

def lower {x : A →+* ℂ} {y : R →+* ℂ} (h : x.comp f = y) :
    Sol y K ≃ Sol x (fiber f K) :=
  letI := f.toAlgebra
  (adjust h.symm K).trans Sol.tensorEquiv.symm

theorem lower_cont {S : Type} [TopologicalSpace S] (x : S → A →+* ℂ) (y : S → R →+* ℂ)
    (h : ∀ s, (x s).comp f = y s) (u : ∀ s, Sol (y s) K)
    (cx : ∀ a, Continuous fun s => x s a) (cu : ∀ i, Continuous fun s => u s i)
    (b : fiber f K) :
    Continuous (fun s => lower f K (h s) (u s) b) := by
  let := f.toAlgebra
  change A ⊗[R] K at b
  induction b with
  | add a b ha hb => simp only [map_add];exact ha.add hb
  | tmul a i =>
    exact ((cx a).mul (cu i)).congr fun s =>
      (Sol.extendTensor_tmul (adjust (h s).symm K (u s)) a i).symm

theorem lower_map {x x' : A →+* ℂ} {y y' : R →+* ℂ} (h : x.comp f = y)
    (h' : x'.comp f = y') (u : Sol y K) (v : Sol y' K) (σ : ℂ →+* ℂ)
    (e : ∀ a, σ (x a) = x' a) (d : ∀ i, σ (u i) = v i) :
    (lower f K h' v).toRingHom = σ.comp (lower f K h u).toRingHom := by
  let := f.toAlgebra
  apply RingHom.ext
  intro b
  change A ⊗[R] K at b
  induction b with
  | add a b ha hb => rw [map_add,map_add,ha,hb]
  | tmul a i =>
    exact (Sol.extendTensor_tmul (adjust h'.symm K v) a i).trans
      ((show x' a * v i = σ (x a * u i) by rw [map_mul,e,d]).trans
        (congrArg σ (Sol.extendTensor_tmul (adjust h.symm K u) a i).symm))

end AbsoluteHodge.Bridge.Disk.Shore
