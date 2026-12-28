module
public import Bridge.AffineTwoDegrees
public import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.Polarizations.HodgeOperators
import OAI.NumberTheory.Transcendence.PeriodBounds.GeometricFamilies.FunctorialityProofs
import OAI.NumberTheory.Transcendence.PeriodBounds.GeometricFamilies.GeneratorsProofs

/-! Use one actual product scheme for both rows. Subquotients
survive a change of marking and the tensor-single isomorphism. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.Affine
open AlgebraicGeometry CategoryTheory MonoidalCategory Matrix Module
open OAI.NumberTheory.Transcendence Cell PeriodBounds.MarkedSystems PeriodBounds.GeometricFamilies
set_option maxHeartbeats 1700000
variable {H : Hall} {X Y Z : SchFT H.A} {p : ℕ} [Fact p.Prime]
    {I J I' J' : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    [Fintype I'] [Fintype J'] [DecidableEq I'] [DecidableEq J']
    {R : HodgeSystem p H I} {U : HodgeSystem p H J}
    {R' : HodgeSystem p H I'} {U' : HodgeSystem p H J'} {i j i' j' d : ℤ}

def Piece (X : SchFT H.A) (i : ℤ) (R : HodgeSystem p H I) : Prop :=
  Compatible (single X) ∧ ∀ (n : ℕ) (m : Marking H (Fin n) (single X) i)
    (A : HodgeSystem p H (Fin n)), m.DefinesRail A → R.SQ A

theorem chooseRail (H : Hall) (p : ℕ) [Fact p.Prime] (X : Cell (SchFT H.A))
    (i : ℤ) (h : Compatible X) :
    ∃ (n : ℕ) (m : Marking H (Fin n) X i) (A : HodgeSystem p H (Fin n)), m.DefinesRail A := by
  let := BettiMarkingLaws.holds
  let := MarkedGeneratorLaws.holds
  obtain ⟨n,m,_⟩ := BettiMarkingLaws.lattice H (BettiMarkingLaws.solid h) i
  obtain ⟨A,r,_⟩ := MarkedGeneratorLaws.rail p h m
  exact ⟨n,m,A,r⟩

theorem via_iso {C : Cell (SchFT H.A)} (e : C ≅ single Z) (hz : Compatible (single Z))
    (parts : Compatible C → ∀ (n : ℕ) (m : Marking H (Fin n) C d)
      (A : HodgeSystem p H (Fin n)), m.DefinesRail A → R.SQ A) : Piece Z d R := by
  let := BettiMarkingLaws.holds
  let := MarkedGeneratorLaws.holds
  have h : Compatible C := by
    obtain ⟨D,⟨i⟩⟩ := hz
    exact ⟨D,⟨i.trans e.symm⟩⟩
  obtain ⟨n,m,A,ha⟩ := chooseRail H p C d h
  refine ⟨hz,fun l k B hb => (parts h n m A ha).trans ?_⟩
  obtain ⟨g,hg⟩ := MarkedGeneratorLaws.rail_map h hz ha hb e.inv
  suffices mono : g.Mono from mono.sq
  intro x y eq
  apply (m.b H.zero).equivFun.symm.injective
  apply (pullBIso (H.seat (H.loc H.zero)) ℚ d e.symm).injective
  change pullB _ ℚ d e.inv _ = pullB _ ℚ d e.inv _
  simp only [Basis.equivFun_symm_apply,map_sum,map_smul]
  refine ((hg H.zero).mulVec x).trans (Eq.trans ?_ ((hg H.zero).mulVec y).symm)
  rw [eq]

theorem Piece.of_rail {m : Marking H I (single X) i} (hx : Compatible (single X))
    (ha : m.DefinesRail R) : Piece X i R := by
  let := BettiMarkingLaws.holds
  let := MarkedGeneratorLaws.holds
  refine ⟨hx,fun n k B hb => ?_⟩
  obtain ⟨g,hg⟩ := MarkedGeneratorLaws.rail_map hx hx ha hb (𝟙 _)
  suffices mono : g.Mono from mono.sq
  intro x y eq
  apply (m.b H.zero).equivFun.symm.injective
  apply (pullBIso (H.seat (H.loc H.zero)) ℚ i (Iso.refl _)).injective
  change pullB _ ℚ i (𝟙 _) _ = pullB _ ℚ i (𝟙 _) _
  simp only [Module.Basis.equivFun_symm_apply,map_sum,map_smul]
  refine ((hg H.zero).mulVec x).trans (Eq.trans ?_ ((hg H.zero).mulVec y).symm)
  rw [eq]

theorem Piece.prod (r : Piece X i R) (u : Piece Y j U) (h : i+j=d)
    (hz : Compatible (single (X.prod Y))) : Piece (X.prod Y) d (R.tensor U) := by
  apply via_iso (tensorSingleIso (SFT.prodFunctor _) X Y) hz
  intro hc l c V hv
  obtain ⟨n,a,A,ha⟩ := chooseRail H p _ i r.1
  obtain ⟨k,b,B,hb⟩ := chooseRail H p _ j u.1
  obtain ⟨g,mono,_⟩ := cross_system h a b c r.1 u.1 hc ha hb hv
  exact ((r.2 n a A ha).tensor (u.2 k b B hb)).trans mono.sq

theorem Piece.combine (r : Piece X i R) (u : Piece Y j U) (h : i+j=d)
    (r' : Piece X i' R') (u' : Piece Y j' U') (h' : i'+j'=d)
    (ne : i ≠ i') (hz : Compatible (single (X.prod Y))) :
    Piece (X.prod Y) d ((R.tensor U).sum (R'.tensor U')) := by
  apply via_iso (tensorSingleIso (SFT.prodFunctor _) X Y) hz
  intro hc l c V hv
  obtain ⟨n,a,A,ha⟩ := chooseRail H p _ i r.1
  obtain ⟨k,b,B,hb⟩ := chooseRail H p _ j u.1
  obtain ⟨n',a',A',ha'⟩ := chooseRail H p _ i' r'.1
  obtain ⟨k',b',B',hb'⟩ := chooseRail H p _ j' u'.1
  obtain ⟨g,mono,_⟩ := two_degrees h a b c h' a' b' ne r.1 u.1 hc ha hb ha' hb' hv
  exact (((r.2 n a A ha).tensor (u.2 k b B hb)).sum
    ((r'.2 n' a' A' ha').tensor (u'.2 k' b' B' hb'))).trans mono.sq

#print axioms Piece.of_rail
#print axioms Piece.prod
#print axioms Piece.combine
end AbsoluteHodge.Bridge.Affine
