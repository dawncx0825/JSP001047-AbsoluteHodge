module
public import Bridge.AffineKunneth
import OAI.NumberTheory.Transcendence.Geo.Betti.KunBProof
import OAI.NumberTheory.Transcendence.PeriodBounds.GeometricFamilies.VariationProofs

/-! Two distinct degrees on the first factor can be used simultaneously.
This combines the unit and variable summands without assuming that
their images in a third system are disjoint. -/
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

omit [DecidableEq L] in
private theorem read_cross (s : H.Mark) (x : I × J → ℚ) :
    (c.b s).equivFun.symm (crossMatrix h a b c s *ᵥ x) =
      kunιB _ ℚ X Y h (((a.b s).tensorProduct (b.b s)).equivFun.symm x) := by
  obtain ⟨x,rfl⟩ := ((a.b s).tensorProduct (b.b s)).equivFun.surjective x
  unfold crossMatrix
  rw [LinearEquiv.symm_apply_apply,Basis.equivFun_apply,LinearMap.toMatrix_mulVec_repr]
  exact (c.b s).equivFun.symm_apply_apply _

variable {i' j' : ℤ} (h' : i'+j'=d)
    {I' J' : Type} [Fintype I'] [Fintype J'] [DecidableEq I'] [DecidableEq J']
    (a' : Marking H I' X i') (b' : Marking H J' Y j')
    {R' : HodgeSystem p H I'} {U' : HodgeSystem p H J'}

theorem two_degrees (ne : i ≠ i') (hx : Compatible X) (hy : Compatible Y)
    (hz : Compatible (X ⊗ Y)) (ha : a.DefinesRail R) (hb : b.DefinesRail U)
    (ha' : a'.DefinesRail R') (hb' : b'.DefinesRail U') (hc : c.DefinesRail V) :
    ∃ g : ((R.tensor U).sum (R'.tensor U')).Map V, g.Mono ∧
      ∀ t, g.β = fromCols (crossMatrix h a b c t) (crossMatrix h' a' b' c t) := by
  let := Betti.AnRegular.assembled
  let := KunB.assemblyStep
  obtain ⟨f,m,r⟩ := cross_system h a b c hx hy hz ha hb hc
  obtain ⟨g,n,t⟩ := cross_system h' a' b' c hx hy hz ha' hb' hc
  refine ⟨f.copair g,?_,fun s => by rw [HodgeSystem.Map.copair_β,r s,t s]⟩
  intro x y eq
  rw [HodgeSystem.Map.copair_β,r H.zero,t H.zero,fromCols_mulVec,fromCols_mulVec] at eq
  have e := congrArg (c.b H.zero).equivFun.symm eq
  simp only [map_add,read_cross] at e
  have l := congrArg (kunπB _ ℚ X Y h) e
  have k := congrArg (kunπB _ ℚ X Y h') e
  simp only [map_add,kunπB_kunιB,kunπB_kunιB_ne _ _ _ _ ne,add_zero] at l
  simp only [map_add,kunπB_kunιB,kunπB_kunιB_ne _ _ _ _ ne.symm,zero_add] at k
  have el := ((a.b H.zero).tensorProduct (b.b H.zero)).equivFun.symm.injective l
  have er := ((a'.b H.zero).tensorProduct (b'.b H.zero)).equivFun.symm.injective k
  funext z
  cases z with
  | inl i => exact congrFun el i
  | inr i => exact congrFun er i

#print axioms two_degrees
end AbsoluteHodge.Bridge.Affine
