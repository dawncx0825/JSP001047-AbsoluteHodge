module
public import Bridge.TatePieces

/-! Match the weights by reindexing, with no choice of periods. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.RankTest.Tate
open AlgebraicGeometry CategoryTheory
open OAI.NumberTheory.Transcendence Groups PeriodBounds MarkedSystems
open Disk AbsoluteHodge.Bridge.Affine
open HodgeSystem.ReindexedSystem
set_option maxHeartbeats 2200000
set_option synthInstance.maxSize 4096
variable {W : Hall} {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  {A : HodgeSystem 2 W I} {B : HodgeSystem 2 W J} {Y : SchFT W.A} {d : ℤ}


local notation "T" => line W
theorem split_right (A : HodgeSystem 2 W I) (x y : ℤ) :
    (A.tensor (T (x+y))).SQ ((A.tensor (T x)).tensor (T y)) :=
  ((HodgeSystem.SQ.refl A).tensor (combine_line W x y)).trans
    (HodgeSystem.ReindexedSystem.assoc A (T x) (T y)).symm.mono.sq

theorem split_left (A : HodgeSystem 2 W I) (x y : ℤ) :
    (A.tensor (T (x+y))).SQ ((T x).tensor ((T y).tensor A)) :=
  (HodgeSystem.ReindexedSystem.swap A _).mono.sq.trans (((combine_line W x y).tensor
    (HodgeSystem.SQ.refl A)).trans (HodgeSystem.ReindexedSystem.assoc _ _ _).mono.sq)

theorem collapse (A : HodgeSystem 2 W I) (x y : ℤ) :
    ((A.tensor (T x)).tensor (T y)).SQ (A.tensor (T (x+y))) :=
  (HodgeSystem.ReindexedSystem.assoc _ _ _).mono.sq.trans ((HodgeSystem.SQ.refl _).tensor
    (HodgeSystem.ReindexedSystem.powers 2 W x y (Equiv.prodUnique Unit Unit)).mono.sq)

theorem put_left (A : HodgeSystem 2 W I) (x y z : ℤ) :
    (A.tensor (T (x+y+z))).SQ (((T x).tensor ((T y).tensor A)).tensor (T z)) :=
  (split_right A _ _).trans ((split_left A x y).tensor (HodgeSystem.SQ.refl _))

theorem prepend (A : HodgeSystem 2 W I) : A.SQ ((T 0).tensor A) :=
  (HodgeSystem.ReindexedSystem.unit A).symm.mono.sq

theorem append (A : HodgeSystem 2 W I) : A.SQ (A.tensor (T 0)) :=
  (prepend A).trans (HodgeSystem.ReindexedSystem.swap _ _).mono.sq

theorem pack_sum (M : HodgeSystem 2 W I) (q e a : ℤ) :
    (((T 0).sum (M.tensor (T q))).tensor (T (-e))).SQ
      (((T (-2*e)).tensor (((T (e-a)).tensor ((T 0).tensor (T 0))).sum
        ((T 0).tensor ((T (e+q-a)).tensor M)))).tensor (T a)) := by
  have low : ((T 0).tensor (T (-e))).SQ
      (((T (-2*e)).tensor ((T (e-a)).tensor ((T 0).tensor (T 0)))).tensor (T a)) := by
    have g := (prepend (T 0)).tensor (HodgeSystem.SQ.refl (T (-e)))
    rw [show -e = -2*e + (e-a) + a by ring] at g
    rw [show -e = -2*e + (e-a) + a by ring]
    exact g.trans (put_left _ _ _ _)
  have high : ((M.tensor (T q)).tensor (T (-e))).SQ
      (((T (-2*e)).tensor ((T 0).tensor ((T (e+q-a)).tensor M))).tensor (T a)) := by
    refine (collapse M q (-e)).trans ?_
    rw [show q + -e = -2*e + (e+q-a) + a by ring]
    exact (put_left M (-2*e) (e+q-a) a).trans
      (((HodgeSystem.SQ.refl _).tensor (prepend _)).tensor (HodgeSystem.SQ.refl _))
  refine (HodgeSystem.ReindexedSystem.distribute _ _ _).mono.sq.trans ((low.sum high).trans ?_)
  exact (HodgeSystem.ReindexedSystem.distribute _ _ _).symm.mono.sq.trans
    ((HodgeSystem.ReindexedSystem.distribute' _ _ _).symm.mono.sq.tensor (HodgeSystem.SQ.refl _))

#print axioms pack_sum
end AbsoluteHodge.Bridge.RankTest.Tate
