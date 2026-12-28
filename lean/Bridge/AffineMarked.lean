module
public import Bridge.AffineRelative
public import Bridge.AffineTraceLine
public import OAI.NumberTheory.Transcendence.PeriodBounds.GeometricFamilies.Marking.Generators
import OAI.NumberTheory.Transcendence.PeriodBounds.GeometricFamilies.FunctorialityProofs
import OAI.NumberTheory.Transcendence.PeriodBounds.GeometricFamilies.GeneratorsProofs

/-! One injective Betti fiber makes the pullback a monomorphism
of the full marked systems, including arithmetic transport. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.Affine
open AlgebraicGeometry CategoryTheory Matrix
open OAI.NumberTheory.Transcendence Betti Cell PeriodBounds.MarkedSystems
open PeriodBounds.GeometricFamilies
set_option maxHeartbeats 1300000
variable {H : Hall} {p : ℕ} [Fact p.Prime]
    {I : Type} [DecidableEq I] [Fintype I]
    {X A : SchFT H.A} {i : ℤ} {m : Marking H I (single X) i}
    {R : HodgeSystem p H I}

theorem marked_injection (hx : Compatible (single X)) (ha : Compatible (single A))
    (hm : m.DefinesRail R) (f : A ⟶ X) (s : H.Mark)
    (inj : Function.Injective (pullH ℚ (f.an (H.seat (H.loc s))) i)) :
    ∃ (n : ℕ) (u : Marking H (Fin n) (single A) i) (Y : HodgeSystem p H (Fin n))
        (g : R.Map Y), u.Lattice ∧ u.DefinesRail Y ∧ Y.Integral ∧ Y.BettiIntegral ∧
        g.Mono ∧ ∀ t v, pullB (H.seat (H.loc t)) ℚ i (singleMap f)
          ((m.b t).equivFun.symm v) = (u.b t).equivFun.symm (g.β *ᵥ v) := by
  let := BettiMarkingLaws.holds
  let := MarkedGeneratorLaws.holds
  obtain ⟨n,u,hu⟩ := BettiMarkingLaws.lattice H (BettiMarkingLaws.solid ha) i
  obtain ⟨Y,hY,_⟩ := MarkedGeneratorLaws.rail p ha u
  obtain ⟨j,l⟩ := BettiMarkingLaws.integral hY.toDefinesArithmeticTransport hu
  obtain ⟨g,hg⟩ := MarkedGeneratorLaws.rail_map hx ha hm hY (singleMap f)
  have read (t : H.Mark) (v : I → ℚ) :
      pullB (H.seat (H.loc t)) ℚ i (singleMap f) ((m.b t).equivFun.symm v) =
        (u.b t).equivFun.symm (g.β *ᵥ v) := by
    simp only [Module.Basis.equivFun_symm_apply,map_sum,map_smul]
    exact (hg t).mulVec v
  refine ⟨n,u,Y,g,hu,hY,j,l,?_,read⟩
  intro x y e
  apply (m.b s).equivFun.symm.injective
  apply (singleB (H.seat (H.loc s)) ℚ i X).injective
  apply inj
  rw [← singleB_pullB,← singleB_pullB,read,read,e]

#print axioms marked_injection
end AbsoluteHodge.Bridge.Affine
