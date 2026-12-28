module
public import Bridge.SeedMarkedDual
import OAI.NumberTheory.Transcendence.PeriodBounds.GeometricFamilies.FunctorialityProofs
import OAI.NumberTheory.Transcendence.PeriodBounds.GeometricFamilies.GeneratorsProofs

/-! Remove the auxiliary top line by a subquotient, without requiring
an arithmetic identification of the two primitive variations. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.RankTest.Tate
open AlgebraicGeometry CategoryTheory Matrix Filter
open OAI.NumberTheory.Transcendence Groups PeriodBounds MarkedSystems GeometricFamilies Puiseux
open Disk Disk.Shore AbsoluteHodge.Bridge.Affine
set_option maxHeartbeats 2500000
variable {W : Hall} {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
open Cell

theorem rail_sq {X : SchFT W.A} {i : ℤ}
    {m : Marking W I (single X) i} {R : HodgeSystem 2 W I}
    {k : Marking W J (single X) i} {B : HodgeSystem 2 W J}
    (hx : Compatible (single X)) (ha : m.DefinesRail R) (hb : k.DefinesRail B) :
    R.SQ B := by
  let := BettiMarkingLaws.holds
  let := MarkedGeneratorLaws.holds
  obtain ⟨g,hg⟩ := MarkedGeneratorLaws.rail_map hx hx ha hb (𝟙 _)
  suffices mono : g.Mono from mono.sq
  intro x y eq
  apply (m.b W.zero).equivFun.symm.injective
  apply (pullBIso (W.seat (W.loc W.zero)) ℚ i (Iso.refl _)).injective
  change pullB _ ℚ i (𝟙 _) _ = pullB _ ℚ i (𝟙 _) _
  simp only [Module.Basis.equivFun_symm_apply,map_sum,map_smul]
  refine ((hg W.zero).mulVec x).trans (Eq.trans ?_ ((hg W.zero).mulVec y).symm)
  rw [eq]


theorem top_unit (inj : Function.Injective W.a) {S : SchFT W.A} {d : ℕ}
    (hs : Smooth S.π) (hp : IsProjective S.π) (hd : ∀ x, S.π.rdim x = d)
    [Nonempty I] {k : Marking W I (single S) (2*(d:ℤ))} {T : HodgeSystem 2 W I}
    (h : k.DefinesRail T) : (line W 0).SQ (T.tensor (line W d)) := by
  obtain ⟨y⟩ := marked_nonempty k W.zero
  let Y := SnPair.compact S
  have hc : Compatible (Cell.single S) := Compatible.single Y
  have u := unit_of_point hc y (unit_any W)
  obtain ⟨l,m,A,r⟩ := chooseRail W 2 (Cell.single S) 0 hc
  obtain ⟨e,n,M,t⟩ := chooseRail W 2 (Cell.single S) (2*(d:ℤ)) hc
  have a := u.2 l m A r
  have ne : Nonempty (Fin l) := by
    by_contra! empty
    have : IsEmpty (Fin l) := empty
    have hs₀ := (m.b W.zero).equivFun.injective.subsingleton
    have hpt := (Cell.singleB (W.seat (W.loc W.zero)) ℚ 0 S).symm.injective.subsingleton
    have eq := hpt.elim (Betti.constClass _ (1:ℚ)) (Betti.constClass _ 0)
    have hval := congrArg (fun z => Betti.value y z) eq
    rw [Betti.value_constClass,Betti.value_constClass] at hval
    exact one_ne_zero hval
  have pair := projective_duality W inj S hs hp d hd 0 l m A r e n M t
  have v := pair.dual_sq inj
  have sq : (line W 0).SQ (M.tensor (line W d)) :=
    (dual_unit W).trans ((a.trans (append A)).dual.trans v)
  exact sq.trans ((rail_sq hc t h).tensor (HodgeSystem.SQ.refl _))

#print axioms rail_sq
#print axioms top_unit
end AbsoluteHodge.Bridge.RankTest.Tate
