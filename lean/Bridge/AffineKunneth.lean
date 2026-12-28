module
public import Bridge.AffineCrossHodge
import OAI.NumberTheory.Transcendence.Geo.Betti.KunBProof
import OAI.NumberTheory.Transcendence.PeriodBounds.GeometricFamilies.VariationProofs
import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.SpreadDescent.GenericPaths

/-! A Künneth summand in the category of marked Hodge systems.
The displayed rational matrix works at all marks and on all routes. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.Affine
open AlgebraicGeometry Matrix CategoryTheory MonoidalCategory Module
open OAI.NumberTheory.Transcendence Cell MumfordTate Groups
open PeriodBounds.MarkedSystems PeriodBounds.GeometricFamilies
set_option maxHeartbeats 1500000

variable {H : Hall} {X Y : Cell (SchFT H.A)} {i j d : ℤ} (h : i+j=d)
    {I J L : Type} [DecidableEq I] [Fintype I] [DecidableEq J] [Fintype J]
    [DecidableEq L] [Fintype L] (a : Marking H I X i) (b : Marking H J Y j)
    (c : Marking H L (X ⊗ Y) d) {p : ℕ} [Fact p.Prime]
    {A : ArithmeticSystem p H I} {B : ArithmeticSystem p H J} {C : ArithmeticSystem p H L}

    {R : HodgeSystem p H I} {U : HodgeSystem p H J} {V : HodgeSystem p H L}

theorem cross_system (hx : Compatible X) (hy : Compatible Y) (hz : Compatible (X ⊗ Y))
    (ha : a.DefinesRail R) (hb : b.DefinesRail U) (hc : c.DefinesRail V) :
    ∃ g : (R.tensor U).Map V, g.Mono ∧ ∀ t, g.β = crossMatrix h a b c t := by
  obtain ⟨s,hs⟩ := H.dense_loc_injective.nonempty
  let g : (R.tensor U).Map V := {
    β := crossMatrix h a b c s
    ar := fun x y r => cross_ar h a b c ha.toDefinesArithmeticTransport
      hb.toDefinesArithmeticTransport hc.toDefinesArithmeticTransport s hs x y r
    morph := fun t => by
      rw [cross_const h a b c hx hy hz s t]
      exact cross_mhs h a b c ha hb hc t }
  refine ⟨g,?_,cross_const h a b c hx hy hz s⟩
  let := Betti.AnRegular.assembled
  let := KunB.assemblyStep
  let z := (a.b s).tensorProduct (b.b s)
  intro x y eq
  obtain ⟨x,rfl⟩ := z.equivFun.surjective x
  obtain ⟨y,rfl⟩ := z.equivFun.surjective y
  change crossMatrix h a b c s *ᵥ z.equivFun x = crossMatrix h a b c s *ᵥ z.equivFun y at eq
  unfold crossMatrix at eq
  rw [Basis.equivFun_apply,Basis.equivFun_apply,LinearMap.toMatrix_mulVec_repr,
    LinearMap.toMatrix_mulVec_repr] at eq
  exact congrArg z.equivFun ((kunιB_injective _ ℚ X Y h) ((c.b s).equivFun.injective eq))

#print axioms cross_system
end AbsoluteHodge.Bridge.Affine
