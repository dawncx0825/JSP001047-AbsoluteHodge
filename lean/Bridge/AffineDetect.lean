module
public import Bridge.AffinePointed
import OAI.NumberTheory.Transcendence.PeriodBounds.GeometricFamilies.FunctorialityProofs
import OAI.NumberTheory.Transcendence.PeriodBounds.GeometricFamilies.GeneratorsProofs

/-! Detect classes from the original marking on the affine slice.
One and the same pointed passage works for every input rail and degree. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.Affine
open AlgebraicGeometry CategoryTheory Matrix
open OAI.NumberTheory.Transcendence Betti Cell PeriodBounds.MarkedSystems
open PeriodBounds.GeometricFamilies
set_option maxHeartbeats 1600000

variable {H : Hall} {X : SchFT H.A} {m : ℕ} (S : Slice X m)
    {p : ℕ} [Fact p.Prime] {i : ℤ} {I : Type} [DecidableEq I] [Fintype I]
    {b : Marking H I (single X) i} {R : HodgeSystem p H I}

theorem Slice.detect (hx : Compatible (single X)) (hm : b.DefinesRail R) (hi : i ≤ m) :
    ∃ (n : ℕ) (u : Marking S.D (Fin n) (single S.A) i)
      (Y : HodgeSystem p S.D (Fin n)) (g : (R.pull S.F).Map Y),
      u.Lattice ∧ u.DefinesRail Y ∧ Y.Integral ∧ Y.BettiIntegral ∧ g.Mono ∧
      ∀ t v, pullB (S.D.seat (S.D.loc t)) ℚ i (singleMap S.g)
        ((Along.singleCart S.back).pullB ℚ i (S.F.seatOfEq (S.F.loc_lift t).symm)
          ((b.b (S.F.lift t)).equivFun.symm v)) = (u.b t).equivFun.symm (g.β *ᵥ v) := by
  let := BettiMarkingLaws.holds
  let := MarkedGeneratorLaws.holds
  have hc := Along.isCart_singleCart S.back
  obtain ⟨b',h⟩ := BettiMarkingLaws.pull b S.F _ hc
  have hr := MarkedGeneratorLaws.rail_pull hx hc h hm
  obtain ⟨n,u,Y,g,l,r,j,k,mono,read⟩ :=
    marked_injection (hx.pull hc) S.good hr S.g S.D.zero (S.inj i hi)
  refine ⟨n,u,Y,g,l,r,j,k,mono,fun t v => ?_⟩
  rw [← read]
  simp only [Module.Basis.equivFun_symm_apply,map_sum,map_smul,h t]

#print axioms Slice.detect
end AbsoluteHodge.Bridge.Affine
