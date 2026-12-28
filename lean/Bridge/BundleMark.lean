module
public import Bridge.BundleMap
import OAI.NumberTheory.Transcendence.PeriodBounds.GeometricFamilies.FunctorialityProofs
import OAI.NumberTheory.Transcendence.PeriodBounds.GeometricFamilies.GeneratorsProofs
import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.SystemMaps
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.Affine
open AlgebraicGeometry CategoryTheory Limits Filter Set
open OAI.NumberTheory.Transcendence Betti SFT PeriodBounds.MarkedSystems
set_option maxHeartbeats 1200000

open Cell Matrix PeriodBounds.GeometricFamilies
variable {H : Hall} {I J : Type} [Fintype I] [DecidableEq I] [Fintype J]
  {X A : SchFT H.A} {i : ℤ} {m : Marking H I (single X) i}
  {R : HodgeSystem 2 H I}

theorem joint_mark (hx : Compatible (single X)) (ha : Compatible (single A))
    (hm : m.DefinesRail R) (f : J → (A ⟶ X)) (s : H.Mark)
    (inj : jointly (fun j => (f j).an (H.seat (H.loc s))) i) :
    ∃ (n : ℕ) (u : Marking H (Fin n) (single A) i) (Y : HodgeSystem 2 H (Fin n))
        (g : R.Map Y), u.Lattice ∧ u.DefinesRail Y ∧ Y.Integral ∧ Y.BettiIntegral ∧ g.Mono := by
  classical
  let := BettiMarkingLaws.holds
  let := MarkedGeneratorLaws.holds
  obtain ⟨n,u,hu⟩ := BettiMarkingLaws.lattice H (BettiMarkingLaws.solid ha) i
  obtain ⟨Y,hY,_⟩ := MarkedGeneratorLaws.rail 2 ha u
  obtain ⟨a,b⟩ := BettiMarkingLaws.integral hY.toDefinesArithmeticTransport hu
  let t := H.seat (H.loc s)
  have read (L : Finset J) : ∃ g : R.Map Y, ∀ v,
      (∑ j ∈ L, pullH ℚ ((f j).an t) i)
        (singleB t ℚ i X ((m.b s).equivFun.symm v)) =
      singleB t ℚ i A ((u.b s).equivFun.symm (g.β *ᵥ v)) := by
    induction L using Finset.induction_on with
    | empty => exact ⟨0,by simp⟩
    | @insert j L hj ih =>
      obtain ⟨k,hk⟩ := ih
      obtain ⟨g,hg⟩ := MarkedGeneratorLaws.rail_map hx ha hm hY (singleMap (f j))
      refine ⟨g+k,fun v => ?_⟩
      rw [Finset.sum_insert hj,LinearMap.add_apply,hk,HodgeSystem.Map.add_β,add_mulVec,
        map_add,map_add,← singleB_pullB]
      congr 2
      simp only [Module.Basis.equivFun_symm_apply,map_sum,map_smul]
      exact (hg s).mulVec v
  obtain ⟨g,hg⟩ := read Finset.univ
  refine ⟨n,u,Y,g,hu,hY,a,b,?_⟩
  intro x y e
  apply (m.b s).equivFun.symm.injective
  apply (singleB t ℚ i X).injective
  apply inj
  rw [hg,hg,e]

#print axioms joint_mark
end AbsoluteHodge.Bridge.Affine

