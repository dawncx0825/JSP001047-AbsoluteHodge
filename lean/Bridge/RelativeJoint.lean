module
public import Bridge.RelativeCriterion
public import Bridge.OrbitRealWitness

/-! Allow several rational maps at the same fiber. In particular, the
primitive quotient need not be an irreducible vertical representation. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.Affine.Pencil
open AlgebraicGeometry CategoryTheory Limits Filter Set
open OAI.NumberTheory.Transcendence IteratedPeriods
open Scheme.Hom LineBundle Scheme.IdealSheafData
set_option maxHeartbeats 2000000

open Matrix Disk OrbitFrame RankTest.Tate
open PeriodBounds PeriodBounds.MarkedSystems PeriodBounds.GeometricFamilies
variable {H : Hall} {C : Cage H} {I J : Type} [DecidableEq I] [Fintype I]
    [DecidableEq J] [Fintype J]

def Joint (C : Cage H) (V : HodgeSystem 2 C.W I) (U : HodgeSystem 2 C.W J) : Prop :=
  ∀ L : Submodule ℚ (I × J → ℚ),
    (∀ g, C.Orbit (V.dual.tensor U).toArithmeticSystem C.W.zero g →
      ∀ v ∈ L, g.val *ᵥ v ∈ L) →
    (∀ f : (V.pull C.gate).Map (U.pull C.gate), f.β.vec ∈ L) → L = ⊤

theorem Joint.generates {V : HodgeSystem 2 C.W I} {U : HodgeSystem 2 C.W J}
    (joint : Joint C V U) : C.Generates (V.dual.tensor U) := by
  let Y := V.dual.tensor U
  let L := Submodule.span ℚ {w | ∃ u : I × J → ℤ, (Y.pull C.gate).Guards u ∧
    ∃ g, C.Orbit Y.toArithmeticSystem C.W.zero g ∧ g.val *ᵥ (fun i => (u i : ℚ)) = w}
  apply generates_gate
  apply joint L
  · intro g hg
    suffices le : L ≤ L.comap g.val.mulVecLin from fun _ hw => le hw
    apply Submodule.span_le.mpr
    rintro _ ⟨v,hv,a,ha,rfl⟩
    apply Submodule.subset_span
    refine ⟨v,hv,g*a,hg.mul ha,?_⟩
    rw [Units.val_mul,← mulVec_mulVec]
    rfl
  · intro f
    obtain ⟨u,d,h⟩ := clear_row f.β.vec
    have hu : (Y.pull C.gate).Guards u := by
      unfold Y
      rw [HodgeSystem.pull_tensor,HodgeSystem.pull_dual]
      exact guards_map f h
    have v : (fun i => (u i : ℚ)) ∈ L := Submodule.subset_span
      ⟨u,hu,1,Cage.orbit_one,by rw [Units.val_one,one_mulVec]⟩
    have eq : (fun i => (u i : ℚ)) = d • f.β.vec := funext h.2
    rw [eq] at v
    simpa only [inv_smul_smul₀ h.1] using L.smul_mem d⁻¹ v

theorem joint_supply {V : HodgeSystem 2 C.W I} [Nonempty I]
    (pol : V.IntegralVariation 0) (inj : Function.Injective H.a)
    {Z : SchFT H.A} {d : ℕ} (hs : Smooth Z.π) (hp : IsProjective Z.π)
    (dim : ∀ z, Z.π.rdim z = d) {k : Marking H Unit (Cell.single Z) (2*(d:ℤ))}
    {R : HodgeSystem 2 H Unit} (rail : k.DefinesRail R) (ar : R.Integral) (bet : R.BettiIntegral)
    (joint : Joint C V ((R.tensor (line H d)).pull (down C))) : DualSupply C V :=
  DualSupply.of_top pol inj hs hp dim rail ar bet joint.generates

#print axioms Joint.generates
#print axioms joint_supply
end AbsoluteHodge.Bridge.Affine.Pencil
