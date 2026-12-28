module
public import Bridge.OrbitRealShoreBlock

/-! The base projection of a transported Puiseux path is the path induced by the coefficient homomorphism. It is enough to test it on constant power series. -/
@[expose] public noncomputable section
set_option maxHeartbeats 720000
namespace AbsoluteHodge.Bridge.Disk.Shore
open AlgebraicGeometry CategoryTheory Set Filter Topology Matrix
open OAI.NumberTheory.Transcendence PeriodBounds PeriodBounds.MarkedSystems Puiseux
open CommAlgCat

open scoped TensorProduct
open LaurentSeries
variable {H W : Hall} {x y : W.Pt} {s t : H.Pt}
    {S T : Setting W.A} {σ : ℂ →+* ℂ}
    (f : Hom W H) (e : f.pt x = s) (d : f.pt y = t)
    (a : ∀ i, S.float (f.ψ i) = HahnSeries.C (s i))
    (k : ∀ i, σ (s i) = t i) {b : W.Route x y}

include a in
theorem base_path (h : Transports S T σ b) : f.send e d b = H.via σ k := by
  apply EtalePathAction.line_ext
  intro A
  refine Equiv.ext fun u => ?_
  let := f.ψ.toAlgebra
  let B := W.A ⊗[H.A] A
  let j : A →+* B := Algebra.TensorProduct.includeRight.toRingHom
  have c (i) : j (algebraMap H.A A i) = algebraMap W.A B (f.ψ i) :=
    (Algebra.TensorProduct.includeRight.commutes i).trans
      (IsScalarTower.algebraMap_apply H.A W.A B i)
  have r : s.toRingHom = x.toRingHom.comp f.ψ := congrArg Sol.toRingHom e.symm
  let v : Sol x.toRingHom B := Sol.extendTensor (adjust r A u)
  have eq : u.toRingHom = v.toRingHom.comp j := by
    refine RingHom.ext fun i => ?_
    exact DFunLike.congr_fun ((Sol.tensorEquiv (σ := x.toRingHom)).apply_symm_apply (adjust r A u)).symm i
  have g : Follows S T σ v.toRingHom (b.sol v).toRingHom :=
    h.followsTrSol ((EtalePathAction.read _).symm v)
  have g' := g.comp f.ψ j c
  rw [← eq] at g'
  have origin : Follows (S.comp f.ψ) (T.comp f.ψ) σ u.toRingHom (σ.comp u.toRingHom) := by
    refine ⟨1,HahnSeries.C.comp u.toRingHom,fun i => ?_,fun i => HasSumAt.C _,fun i => ?_⟩
    · rw [RingHom.comp_apply,u.commutes',expand_one,Setting.comp_float,RingHom.comp_apply,a];rfl
    · rw [RingHom.comp_apply,mapHom_C]
      exact HasSumAt.C _
  have m := f.sol_send e d j (RingHom.ext c) b u v eq
  have result := m.trans ((PP.follows_unique (h.source.comp f.ψ) g' origin).trans
    (Hall.sol_via σ k u).symm)
  exact Sol.ext fun i => DFunLike.congr_fun result i

end AbsoluteHodge.Bridge.Disk.Shore
